-- Prove2me | solution 1 for DynBrooks.overwrite_shared_bank_cell
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:09:36.805259+00:00
-- url     : https://prove2.me/submissions/d0ec90be-6331-4460-873c-32898bdda31f

import Definitions.hex_1f.hex_13.Def_DynBrooks_SharedBankOverwrite

open DynBrooks DynApproxIdx.Main

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem slot_half (k : ℕ) : directorySlot k / 2 = k / 2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

private theorem sameNZ {w} {cells : (ℕ × ℕ) →₀ BitVec w} {atKey : ℕ × ℕ} {v : BitVec w}
    (value : v≠0) (old : cells atKey≠0) (p : ℕ × ℕ) :
    (cells.update atKey v p≠0) ↔ cells p≠0 := by
  by_cases eq : p=atKey
  · subst p
    rw [Finsupp.update_apply,if_pos rfl]
    exact iff_of_true value old
  · rw [Finsupp.update_apply,if_neg eq]

private theorem sameLeaf {w} {cells : (ℕ × ℕ) →₀ BitVec w} {atKey : ℕ × ℕ} {v : BitVec w}
    (value : v≠0) (old : cells atKey≠0) (b q : ℕ) :
    bankPageMinimum (cells.update atKey v) b q=bankPageMinimum cells b q := by
  dsimp only [bankPageMinimum]
  simp only [sameNZ value old]

private theorem sameKeys {w} {cells : (ℕ × ℕ) →₀ BitVec w} {atKey : ℕ × ℕ} {v : BitVec w}
    (value : v≠0) (old : cells atKey≠0) (pages : List ℕ) (b : ℕ) :
    sharedRowKeys (cells.update atKey v) pages b=sharedRowKeys cells pages b := by
  funext i
  simp only [sharedRowKeys]
  split <;> try rfl
  split <;> first | rfl | exact sameLeaf value old _ _

private theorem sameField {base stride i j f g} (hf : f < stride) (hg : g < stride) :
    packedPageField base stride i f=packedPageField base stride j g ↔ i=j ∧ f=g := by
  constructor
  · intro eq
    have e : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
    have m := congrArg (·%stride) e
    have same : f=g := by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using m
    have sec := congrArg (·/stride) e
    have pos : 0 < stride := by omega
    exact ⟨by simpa only [Nat.mul_add_div pos,Nat.div_eq_of_lt hf,Nat.div_eq_of_lt hg,Nat.add_zero] using sec,same⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem identifies {pages : List ℕ} {row f q b k : ℕ} (nd : pages.Nodup) (pos : 0 < row)
    (fq : f%4 < 2) (look : pages[row-1]?=some q) (odd : q%2=1) (found : directorySlot k∈pages) :
    (f/4,2*(q/2)+f%4)=(b,k) ↔ row=pages.idxOf (directorySlot k)+1 ∧ f=4*b+k%2 := by
  have sk := slot_odd k
  have sh := slot_half k
  obtain ⟨valid,eq⟩ := List.getElem?_eq_some_iff.mp look
  have idx : pages.idxOf q=row-1 := by simpa only [← eq] using nd.idxOf_getElem (row-1) valid
  constructor
  · intro h
    have be := congrArg Prod.fst h
    have ke := congrArg Prod.snd h
    change f/4=b at be
    change 2*(q/2)+f%4=k at ke
    have qm : q=directorySlot k := by omega
    rw [qm] at idx
    exact ⟨by omega,by omega⟩
  · rintro ⟨reg,lane⟩
    have r : row-1=pages.idxOf (directorySlot k) := by omega
    rw [r,List.getElem?_idxOf found] at look
    have qm : directorySlot k=q := Option.some.inj look
    apply Prod.ext <;> dsimp only <;> omega

private theorem editLane {w B b k : ℕ} (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ)
    (cache : ℕ → ℕ → ℕ) (v : BitVec w) (hb : b < B) (value : v≠0) (old : cells (b,k)≠0)
    (live : LiveDirectoryPages cells pages) (found : directorySlot k∈pages) (row f : ℕ) :
    sharedLaneWord B pages (cells.update (b,k) v) cache row f =
      if row=pages.idxOf (directorySlot k)+1 ∧ f=4*b+k%2 then v else sharedLaneWord B pages cells cache row f := by
  let i := pages.idxOf (directorySlot k)+1
  let t := 4*b+k%2
  have il : i ≤ pages.length := by simpa [i] using List.idxOf_lt_length_of_mem found
  have ip : 0 < i := by dsimp [i]; omega
  have tl : t < 4*B ∧ t%4 < 2 := by dsimp [t]; omega
  change _ = if row=i ∧ f=t then v else _
  by_cases out : row=0 ∨ pages.length < row
  · have ne : ¬(row=i ∧ f=t) := by omega
    simp only [sharedLaneWord,if_pos out,if_neg ne]
  · have rl : row-1 < pages.length := by omega
    let q := pages[row-1]
    have get : pages[row-1]?=some q := List.getElem?_eq_getElem rl
    have odd : q%2=1 := by
      have qm := List.mem_toFinset.mpr (List.mem_of_getElem? get)
      rw [live.2] at qm
      obtain ⟨a,_,h⟩ := Finset.mem_image.mp qm
      rw [← h]
      exact slot_odd _
    by_cases small : f < 4*B
    · by_cases parity : f%4 < 2
      · simp only [sharedLaneWord,if_neg out,get,Option.getD_some,if_pos small,if_pos parity,Finsupp.update_apply]
        exact if_congr (identifies live.1 (by omega) parity get odd found) rfl rfl
      · have ne : ¬(row=i ∧ f=t) := by omega
        simp only [sharedLaneWord,if_neg out,if_pos small,if_neg parity,if_neg ne,sameLeaf value old]
    · have ne : ¬(row=i ∧ f=t) := by omega
      simp only [sharedLaneWord,if_neg out,if_neg small,if_neg ne]

theorem solution (hput : PackedPutSpec) (hmemory : SharedBankStorageSpec) : SharedBankOverwriteSpec := by
  intro P entry R B bank hb link w ω c s store
  dsimp only
  intro hw hpc lane old nv
  let k := (s.mem 6).toNat
  let v := s.mem 10
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let idx := store.pages.idxOf (directorySlot k)+1
  let field := 4*bank+k%2
  let a := payloadAddress s.mem base bank k
  let d := run P ω s 8
  let cells := c.cells.update (bank,k) v
  have found : directorySlot k∈store.pages := by
    apply List.mem_toFinset.mp
    rw [store.live.2]
    exact Finset.mem_image.mpr ⟨(bank,k),Finsupp.mem_support_iff.mpr old,rfl⟩
  have support : cells.support=c.cells.support := by
    ext x; simp only [Finsupp.mem_support_iff]
    exact sameNZ nv old x
  have sameK (b : ℕ) : sharedRowKeys cells store.pages b=sharedRowKeys c.cells store.pages b :=
    sameKeys nv old store.pages b
  have pointers (key : ℕ) : (s.mem (directorySlot key)).toNat=2*stride*pageNumber store.pages (directorySlot key) :=
    store.directory _ (slot_odd _)
  have fsmall : field < stride := by dsimp [field,stride,sharedBankStride]; omega
  have aeq : a=packedPageField base stride idx field := by
    rw [show a=payloadAddress s.mem base bank k from rfl,payloadAddress,pointers,pageNumber,if_pos found,
      packedPageField,payloadLane]
    dsimp [idx,field]; ring
  have large : 2*base ≤ a := by rw [aeq]; unfold packedPageField; omega
  have ae : a%2=0 := by rw [aeq]; simp [packedPageField,Nat.add_mod]
  have ok := (hmemory.2.2 R B w c s store).1
  obtain ⟨_,stored,_,_,prefixes⟩ := hput P entry base B stride bank store.pages link
    (by dsimp [base,sharedBankBase]; omega) hb (by dsimp [stride,sharedBankStride]; omega) w ω s c.cells
    hw hpc lane ok pointers found
  obtain ⟨epc,frame,_,_,_,_⟩ := prefixes 8 le_rfl
  change d.mem a=v at stored
  change ∀ x, x≠0 → x≠2 → x≠4 → x≠a → d.mem x=s.mem x at frame
  have before (x : ℕ) (lo : 10 ≤ x) (hi : x < 2*base) : d.mem x=s.mem x :=
    frame _ (by omega) (by omega) (by omega) (by omega)
  have initialCount : 30 < 2*base := by dsimp [base,sharedBankBase]; omega
  let newState : SharedBankStorage R B w cells d.mem := by
    refine {pages:=store.pages,cache:=store.cache,live:=?_,keysFit:=?_,capacity:=?_,valid:=?_,bounded:=?_,
            sizeWord:=?_,pageWord:=?_,counts:=?_,directory:=?_,arena:=?_}
    · exact ⟨store.live.1,by simpa only [support] using store.live.2⟩
    · simpa only [support] using store.keysFit
    · simpa only [support] using store.capacity
    · intro b hh; rw [sameK]; exact store.valid b hh
    · intro b hh; rw [sameK]; exact store.bounded b hh
    · rw [support,before 28 (by decide) (by omega),store.sizeWord]
    · rw [before 30 (by decide) initialCount,store.pageWord]
    · intro b hh
      have addr := show 10 ≤ packedCountReg R b ∧ packedCountReg R b < 2*base by
        dsimp [packedCountReg,packedCoreReg,base,sharedBankBase]; omega
      rw [support,before _ addr.1 addr.2,store.counts b hh]
    · intro x xodd
      rw [frame x (by omega) (by omega) (by omega) (by omega),store.directory _ xodd]
    · intro row f hf
      have formula := editLane c.cells store.pages store.cache v hb nv old store.live found row f
      change d.mem (packedPageField base stride row f)=sharedLaneWord B store.pages cells store.cache row f
      rw [formula]
      change _ = if row=idx ∧ f=field then v else sharedLaneWord B store.pages c.cells store.cache row f
      by_cases position : row=idx ∧ f=field
      · rw [if_pos position,position.1,position.2,← aeq,stored]
      · rw [if_neg position]
        have ne : packedPageField base stride row f≠a := by rw [aeq]; exact fun eq => position ((sameField hf fsmall).mp eq)
        have lower : 10 ≤ packedPageField base stride row f := by unfold packedPageField; omega
        rw [frame _ (by omega) (by omega) (by omega) ne,store.arena _ _ hf]
  refine ⟨epc,stored,⟨newState,?_,?_⟩,frame,?_⟩
  · rfl
  · rfl
  · intro j hj
    obtain ⟨hc,_,hi,ho,hω,hs⟩ := prefixes j hj
    exact ⟨hc,hi,ho,hω,hs⟩
