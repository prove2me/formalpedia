-- Prove2me | solution 1 for DynBrooks.packed_directory_representation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:40:19.418683+00:00
-- url     : https://prove2.me/submissions/cd7fdaf2-ca75-490e-b46e-0a60f8dbdf30

import Definitions.hex_81.hex_21.Def_DynBrooks_PackedPageMemory

open DynBrooks DynApproxIdx.Main

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem slot_half (k : ℕ) : directorySlot k / 2 = k / 2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

private theorem number_bound (pages : List ℕ) (a : ℕ) : pageNumber pages a ≤ pages.length := by
  by_cases hm : a ∈ pages
  · simpa [pageNumber,hm] using List.idxOf_lt_length_of_mem hm
  · simp [pageNumber,hm]

private theorem count_bound {w : ℕ} {cells : (ℕ × ℕ) →₀ BitVec w} {pages : List ℕ}
    (h : LiveDirectoryPages cells pages) : pages.length ≤ cells.support.card := by
  calc
    pages.length = pages.toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ _ := h.2 ▸ Finset.card_image_le

private def field (base stride i b p : ℕ) : ℕ := 2*(base+(stride*i+(4*b+p)))

private theorem read_field {w : ℕ} (base banks stride : ℕ) (pages : List ℕ)
    (cells : (ℕ × ℕ) →₀ BitVec w) (regs aux : ℕ → BitVec w) (i b p : ℕ)
    (hstride : 0 < stride) (lanes : 4*banks ≤ stride) (limit : i ≤ cells.support.card)
    (hb : b < banks) (hp : p < 2) :
    packedPageMemory base banks stride pages cells regs aux (field base stride i b p) =
      (if i=0 then 0 else
        match pages[i-1]? with
        | none => 0
        | some bucket => cells (b,2*(bucket/2)+p)) := by
  have hf : 4*b+p < stride := by omega
  have index : (stride*i+(4*b+p))/stride = i := by
    rw [Nat.mul_add_div hstride,Nat.div_eq_of_lt hf,Nat.add_zero]
  have lane : (stride*i+(4*b+p))%stride = 4*b+p := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hf]
  have quot : (4*b+p)/4=b := by omega
  have rem : (4*b+p)%4=p := by omega
  simp [packedPageMemory,field,index,lane,limit,quot,rem,hb,hp]
  split <;> rfl

theorem solution {w : ℕ} (base banks stride : ℕ)
    (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) (c : Config w)
    (aux : ℕ → BitVec w) (live : LiveDirectoryPages cells pages)
    (hstride : 0 < stride) (lanes : 4*banks ≤ stride)
    (capacity : 2*(base+stride*(cells.support.card+1)) < 2^w) :
    let d := {c with mem := packedPageMemory base banks stride pages cells c.mem aux}
    BankPayloadView base banks d cells ∧
    usedCells d ≤ ((base+stride*(cells.support.card+1)+cells.support.card : ℕ) : ℕ∞) ∧
    (∀ a, a%2 = 0 → a < 2*base → d.mem a = c.mem a) ∧
    (∀ key, (d.mem (directorySlot key)).toNat =
      2*stride*pageNumber pages (directorySlot key)) := by
  let z := cells.support.card
  let N := base+stride*(z+1)
  let d := {c with mem := packedPageMemory base banks stride pages cells c.mem aux}
  have length_le : pages.length ≤ z := count_bound live
  have limit (a : ℕ) : pageNumber pages a ≤ z := (number_bound pages a).trans length_le
  have pointer (k : ℕ) : (d.mem (directorySlot k)).toNat =
      2*stride*pageNumber pages (directorySlot k) := by
    have le := Nat.mul_le_mul_left stride (limit (directorySlot k))
    have cap : 2*stride*pageNumber pages (directorySlot k) < 2^w := by
      apply lt_trans _ capacity
      dsimp [z] at le
      nlinarith
    simp [d,packedPageMemory,slot_odd,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap]
  refine ⟨?_,?_,?_,pointer⟩
  · intro b hb k _
    let i := pageNumber pages (directorySlot k)
    have hi : i ≤ z := limit _
    have hp : k%2 < 2 := Nat.mod_lt _ (by decide)
    have hf : 4*b+(k%2) < stride := by omega
    have add : payloadAddress d.mem base b k = field base stride i b (k%2) := by
      rw [payloadAddress,pointer,payloadLane,field]
      dsimp [i]
      ring
    change payloadAddress d.mem base b k < 2^w ∧ d.mem (payloadAddress d.mem base b k) = cells (b,k)
    rw [add]
    refine ⟨?_,?_⟩
    · have le := Nat.mul_le_mul_left stride hi
      apply lt_trans _ capacity
      change 2*(base+(stride*i+(4*b+k%2))) < 2*(base+stride*(z+1))
      nlinarith
    · change packedPageMemory base banks stride pages cells c.mem aux _ = _
      rw [read_field _ _ _ _ _ _ _ i b (k%2) hstride lanes hi hb hp]
      by_cases existsPage : directorySlot k ∈ pages
      · have idx : i = pages.idxOf (directorySlot k)+1 := by simp [i,pageNumber,existsPage]
        rw [idx,if_neg (by omega),Nat.add_one_sub_one,List.getElem?_idxOf existsPage]
        simp only [slot_half,Nat.div_add_mod]
      · have none : cells (b,k) = 0 := by
          by_contra hv
          apply existsPage
          apply List.mem_toFinset.mp
          rw [live.2]
          exact Finset.mem_image.mpr ⟨(b,k),Finsupp.mem_support_iff.mpr hv,rfl⟩
        simp [i,pageNumber,existsPage,none]
  · let evens := (Finset.range N).image (fun i => 2*i)
    have covered : {a : ℕ | d.mem a ≠ 0} ⊆ ((evens ∪ pages.toFinset : Finset ℕ) : Set ℕ) := by
      intro a ha
      apply Finset.mem_union.mpr
      by_cases odd : a%2=1
      · right
        by_contra no
        have hnone : a ∉ pages := fun m => no (List.mem_toFinset.mpr m)
        exact ha (by simp [d,packedPageMemory,odd,pageNumber,hnone])
      · left
        have hA : a/2 < N := by
          by_contra hlarge
          have high : N ≤ a/2 := by omega
          have hbase : ¬ a/2 < base := by dsimp [N] at high; omega
          have hn : stride*(z+1) ≤ a/2-base := by dsimp [N] at high; omega
          have hq : z+1 ≤ (a/2-base)/stride :=
            (Nat.le_div_iff_mul_le hstride).2 (by simpa only [Nat.mul_comm] using hn)
          have hrow : ¬ (a/2-base)/stride ≤ cells.support.card := by change ¬ _ ≤ z; omega
          exact ha (by simp [d,packedPageMemory,odd,hbase,hrow])
        exact Finset.mem_image.mpr ⟨a/2,Finset.mem_range.mpr hA,by omega⟩
    have enum : evens.card ≤ N := by simpa [evens] using
      (Finset.card_image_le (s:=Finset.range N) (f:=fun i => 2*i))
    have card : (evens ∪ pages.toFinset).card ≤ N+z :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add enum (pages.toFinset_card_le.trans length_le))
    calc
      usedCells d ≤ (((evens ∪ pages.toFinset).card : ℕ) : ℕ∞) := by
        simpa only [usedCells,Set.encard_coe_eq_coe_finsetCard] using Set.encard_mono covered
      _ ≤ _ := by exact_mod_cast card
  · intro a he lo
    have := show a/2 < base by omega
    simp [packedPageMemory,he,this]
