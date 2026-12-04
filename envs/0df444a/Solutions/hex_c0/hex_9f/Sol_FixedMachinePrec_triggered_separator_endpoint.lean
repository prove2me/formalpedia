-- Prove2me | solution 1 for FixedMachinePrec.triggered_separator_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-04T13:55:27.401502+00:00
-- url     : https://prove2.me/submissions/12ee00a3-e1da-423e-ac71-ecfd21e62709

import Mathlib
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_49.hex_e4.Thm_FixedMachinePrec_priority_exchange_decreases_encoding

set_option maxHeartbeats 2000000

open FixedMachinePrec





private theorem union_mem {N} (s : List (Finset (Fin N))) (x) : x ∈ unionSlots s ↔ ∃ A ∈ s, x ∈ A := by
  unfold unionSlots; induction s with | nil => simp | cons A s ih => simp [ih]

private theorem slot_time {N} {s : List (Finset (Fin N))} (hd : s.Pairwise Disjoint) {i} (hi : i < s.length) {x} (hx : x ∈ s[i]) : localTime s x = i+1 := by
  unfold localTime
  congr 1
  apply (List.findIdx_eq hi).mpr
  refine ⟨decide_eq_true hx,?_⟩
  intro j hj; simp only [decide_eq_false_iff_not]
  exact fun h => Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hd j i (hj.trans hi) hi hj) h hx

private theorem location {N} {s : List (Finset (Fin N))} {x} (hx : x ∈ unionSlots s) :
    ∃ (i : ℕ) (hi : i < s.length), x ∈ s[i] := by
  obtain ⟨A,hA,hx⟩ := (union_mem _ _).mp hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hA
  exact ⟨i,hi,hx⟩

private theorem exchange_ok {N m} {p : Fin N → Fin N → Prop} {U S} (h : IsFullSchedule p m U S) {x y}
    (hx : x ∈ U) (hy : y ∈ U) (hlt : localTime S y < localTime S x)
    (before : ∀ a ∈ U, p a x → localTime S a < localTime S y)
    (after : ∀ b ∈ U, p y b → localTime S x < localTime S b) : IsFullSchedule p m U (swapJobs S x y) := by
  let sw := Equiv.swap x y
  let time := localTime S
  have hu : unionSlots S = U := h.2.2.1
  have inside {a i} (hi : i < S.length) (ha : a ∈ S[i]) : a ∈ U := hu ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem hi,ha⟩
  have inc {a b} (ha : a ∈ U) (hb : b ∈ U) (hp : p a b) : time a < time b := by
    obtain ⟨i,hi,hai⟩ := location (hu ▸ ha); obtain ⟨j,hj,hbj⟩ := location (hu ▸ hb)
    change localTime S a < localTime S b; rw [slot_time h.2.1 hi hai,slot_time h.2.1 hj hbj]
    exact Nat.succ_lt_succ (h.2.2.2 i j hi hj a b hai hbj hp)
  have stays (a) (ha : a ∈ U) : sw a ∈ U := by
    by_cases ax : a=x; subst a;simpa [sw] using hy
    by_cases ay : a=y; subst a;simpa [sw] using hx
    simpa [sw,Equiv.swap_apply_of_ne_of_ne ax ay] using ha
  have order {a b} (ha : a ∈ U) (hb : b ∈ U) (hab : p (sw a) (sw b)) : time a < time b := by
    have hxy : x ≠ y := fun eq => (by simpa [eq] using hlt : False)
    have orig := inc (stays a ha) (stays b hb) hab
    have tx : time y < time x := hlt
    change (∀ a ∈ U, p a x → time a < time y) at before
    change (∀ b ∈ U, p y b → time x < time b) at after
    by_cases ax : a=x <;> by_cases ay : a=y <;> by_cases bx : b=x <;> by_cases by' : b=y <;>
      simp_all [sw,Equiv.swap_apply_of_ne_of_ne] <;> grind
  have pos {a b i j} (hi : i < S.length) (hj : j < S.length) (ha : a ∈ S[i]) (hb : b ∈ S[j]) (hp : p (sw a) (sw b)) : i < j := by
    have ht := order (inside hi ha) (inside hj hb) hp
    change localTime S a < localTime S b at ht
    rw [slot_time h.2.1 hi ha,slot_time h.2.1 hj hb] at ht; omega
  refine ⟨?_,?_,?_,?_⟩
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hA
    refine ⟨(Finset.card_image_of_injective _ sw.injective).trans (h.1 _ hA).1,?_⟩
    intro u hu v hv hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact (Nat.lt_irrefl i) (pos hi hi ha hb hp)
  · unfold swapJobs
    apply List.pairwise_map.mpr
    apply h.2.1.imp; intro A B hd
    apply Finset.disjoint_left.mpr; rintro u hu hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu; obtain ⟨b,hb,e⟩ := Finset.mem_image.mp hv
    exact Finset.disjoint_left.mp hd ha (sw.injective e ▸ hb)
  · change unionSlots (swapJobs S x y) = U
    ext a; rw [union_mem]; constructor
    · rintro ⟨B,hB,ha⟩; obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact stays b (hu ▸ (union_mem _ _).mpr ⟨A,hA,hb⟩)
    · intro ha; obtain ⟨A,hA,hb⟩ := (union_mem _ _).mp (hu ▸ stays a ha)
      exact ⟨_,List.mem_map.mpr ⟨A,hA,rfl⟩,Finset.mem_image.mpr ⟨sw a,hb,by simp [sw]⟩⟩
  · intro i j hi hj u v hu hv hp
    simp only [swapJobs,List.length_map] at hi hj
    simp only [swapJobs,List.getElem_map,Finset.mem_image] at hu hv
    obtain ⟨a,ha,rfl⟩ := hu; obtain ⟨b,hb,rfl⟩ := hv
    exact pos hi hj ha hb hp


private theorem advance {N m} (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (U : Finset (Fin N)) (pri : List (Fin N)) (hl : IsPriorityList p U pri) (S : List (Finset (Fin N))) (norm : IsNormalized p m U pri S) (k r t : ℕ) (ext : Finset (Fin N)) (up : ∀ x ∈ ext, ∀ y ∈ U, p x y → y ∈ ext) (range : r ≤ S.length) (rt : r<t) :
  let L := priorityPrefix pri k
  let τ := localTime S
  let row := fun n => S.getD (n-1) ∅
  let early := fun n => ∀ y ∈ U \ L, τ y < n → y ∈ predCone p (row n)
  let exception := fun j => ∃ x ∈ L, τ x = j ∧ r < j ∧ x ∉ (if r=0 then ext else succCone p (row r))
  early r → exception t → (∀ j < t, ¬exception j) → early t := by
  let L := priorityPrefix pri k
  classical
  let τ := localTime S
  let row (r : ℕ) := S.getD (r-1) ∅
  have full := norm.1
  have hu : unionSlots S = U := full.2.2.1
  have loc {x} (h : x ∈ U) := location (hu ▸ h)
  have span {x} (h : x ∈ U) : 1 ≤ τ x ∧ τ x ≤ S.length := by
    obtain ⟨i,hi,hx⟩ := loc h; change 1 ≤ localTime S x ∧ _
    have ht : τ x = i+1 := slot_time full.2.1 hi hx; change 1 ≤ τ x ∧ _;omega
  have atRow {x} (hx : x ∈ U) : x ∈ row (τ x) := by
    obtain ⟨i,hi,hx⟩ := loc hx; have ht : τ x = i+1 := slot_time full.2.1 hi hx
    simpa [ht,row,List.getD_eq_getElem?_getD,hi] using hx
  have inRow {r x} (hr : 1 ≤ r) (hmax : r ≤ S.length) (hx : x ∈ row r) : x ∈ U ∧ τ x = r := by
    have hi : r-1 < S.length := by omega
    have hx' : x ∈ S[r-1] := by simpa [row,List.getD_eq_getElem?_getD,hi] using hx
    exact ⟨hu ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem hi,hx'⟩,(slot_time full.2.1 hi hx').trans (by omega)⟩
  have inc {x y} (hx : x ∈ U) (hy : y ∈ U) (h : p x y) : τ x < τ y := by
    obtain ⟨i,hi,hx'⟩ := loc hx; obtain ⟨j,hj,hy'⟩ := loc hy
    change localTime S x < localTime S y;rw [slot_time full.2.1 hi hx',slot_time full.2.1 hj hy'];exact Nat.succ_lt_succ (full.2.2.2 i j hi hj x y hx' hy' h)
  have sub : L ⊆ U := by
    intro x hx; rw [← hl.2.1]; exact List.mem_toFinset.mpr ((List.take_sublist _ _).subset (List.mem_toFinset.mp hx))
  have low {x} (h : x ∈ U) : x ∈ L ↔ pri.idxOf x < k := List.mem_toFinset.trans (List.mem_take_iff_idxOf_lt (List.mem_toFinset.mp (hl.2.1 ▸ h)))
  have ideal : IsIdealIn p U L := ⟨sub,fun y hy x hx h => (low hx).mpr ((hl.2.2 x hx y (sub hy) h).trans ((low (sub hy)).mp hy))⟩
  let early (r : ℕ) := ∀ y ∈ U \ L, τ y < r → y ∈ predCone p (row r)

  dsimp only
  rintro er ⟨x,hx,timeX,_,notSucc⟩ minBad
  change τ x = t at timeX
  change early r at er
  have before {a} (ha : a ∈ U) (hpax : p a x) : τ a < r := by
    by_contra! h
    have al := ideal.2 x hx a ha hpax
    have at' : τ a < t := timeX ▸ inc ha (sub hx) hpax
    by_cases eq : τ a = r
    · have pos := (span ha).1; have nz : r≠0 := by omega
      rw [if_neg nz] at notSucc
      exact notSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,eq ▸ atRow ha,hpax⟩)
    · have ds : a ∈ (if r=0 then ext else succCone p (row r)) := by by_contra na; exact minBad _ at' ⟨a,al,rfl,by omega,na⟩
      split at ds <;> rename_i hr
      · rw [if_pos hr] at notSucc; exact notSucc (up a ds x (sub hx) hpax)
      · rw [if_neg hr] at notSucc
        obtain ⟨w,hw,hwa⟩ := (Finset.mem_filter.mp ds).2
        exact notSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,hp.2 _ _ _ hwa hpax⟩)
  have successor (y) (hy : y ∈ U \ L) (lo : r ≤ τ y) (up : τ y < t) : ∃ b ∈ U, p y b ∧ τ b ≤ t := by
    by_contra! no
    obtain ⟨hyU,hyL⟩ := Finset.mem_sdiff.mp hy
    have yx : τ y < τ x := timeX ▸ up
    have hs := exchange_ok full (sub hx) hyU yx (fun a ha h => (before ha h).trans_le lo) (fun b hb h => show τ x < τ b from timeX ▸ no b hb h)
    have priLt : pri.idxOf x < pri.idxOf y := by have := (low (sub hx)).mp hx; have := mt (low hyU).mpr hyL;omega
    have improvement := priority_exchange_decreases_encoding m p U pri hl S S full full (τ y) (span hyU).1 (span hyU).2 rfl x y (atRow hyU) (sub hx) yx priLt
    exact (not_lt_of_ge (norm.2 _ hs)) improvement
  have climb (d y) (hy : y ∈ U \ L) (lo : r ≤ τ y) (up : τ y < t) (hd : t-τ y = d) : y ∈ predCone p (row t) := by
    induction d using Nat.strong_induction_on generalizing y with
    | h d ih =>
      obtain ⟨b,hb,hyb,bt⟩ := successor y hy lo up
      have yb := inc (Finset.mem_sdiff.mp hy).1 hb hyb
      rcases bt.lt_or_eq with bl | be
      · have bh : b ∉ L := fun h => (Finset.mem_sdiff.mp hy).2 (ideal.2 b h y (Finset.mem_sdiff.mp hy).1 hyb)
        have hc := ih (t-τ b) (by omega) b (Finset.mem_sdiff.mpr ⟨hb,bh⟩) (by omega) bl rfl
        obtain ⟨w,hw,hw'⟩ := (Finset.mem_filter.mp hc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,hp.2 _ _ _ hyb hw'⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,be ▸ atRow hb,hyb⟩
  have et : early t := by
    intro y hy up
    by_cases lo : r ≤ τ y
    · exact climb _ y hy lo up rfl
    · obtain ⟨w,hw,hyw⟩ := (Finset.mem_filter.mp (er y hy (by omega))).2
      obtain ⟨wu,tw⟩ := inRow (by omega) range hw
      have wh : w ∉ L := fun h => (Finset.mem_sdiff.mp hy).2 (ideal.2 w h y (Finset.mem_sdiff.mp hy).1 hyw)
      have hw' := climb _ w (Finset.mem_sdiff.mpr ⟨wu,wh⟩) (by omega) (by omega) rfl
      obtain ⟨b,hb,hwb⟩ := (Finset.mem_filter.mp hw').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hb,hp.2 _ _ _ hyw hwb⟩
  exact et


theorem solution {N : ℕ} (m : ℕ) (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (U : Finset (Fin N))
    (pri : List (Fin N)) (hl : IsPriorityList p U pri) (S : List (Finset (Fin N))) (norm : IsNormalized p m U pri S)
    (k s : ℕ) (hk : k < U.card) (ext : Finset (Fin N))
    (up : ∀ x ∈ ext, ∀ y ∈ U, p x y → y ∈ ext) :
    let sep := fun L r => if r = 0 then L ⊆ ext else Separates p S L r
    sep (priorityPrefix pri k) s → ∃ t ≥ s, sep (priorityPrefix pri k) t ∧ sep (priorityPrefix pri (k+1)) t ∧
      (s < t → ∃ e ∈ S.getD (t-1) ∅, ∀ y ∈ U \ priorityPrefix pri k, ¬p y e) ∧
      (s < t → ∃ j ∈ priorityPrefix pri (k+1) \ priorityPrefix pri k,
        s < localTime S j ∧ localTime S j ≤ t ∧
        j ∉ (if s=0 then ext else succCone p (S.getD (s-1) ∅))) := by
  classical
  let τ := localTime S
  let row (r : ℕ) := S.getD (r-1) ∅
  have full := norm.1
  have hu : unionSlots S = U := full.2.2.1
  have loc {x} (h : x ∈ U) := location (hu ▸ h)
  have span {x} (h : x ∈ U) : 1 ≤ τ x ∧ τ x ≤ S.length := by
    obtain ⟨i,hi,hx⟩ := loc h; change 1 ≤ localTime S x ∧ _
    have ht : τ x = i+1 := slot_time full.2.1 hi hx; change 1 ≤ τ x ∧ _;omega
  have atRow {x} (hx : x ∈ U) : x ∈ row (τ x) := by
    obtain ⟨i,hi,hx⟩ := loc hx; have ht : τ x = i+1 := slot_time full.2.1 hi hx
    simpa [ht,row,List.getD_eq_getElem?_getD,hi] using hx
  have inRow {r x} (hr : 1 ≤ r) (hmax : r ≤ S.length) (hx : x ∈ row r) : x ∈ U ∧ τ x = r := by
    have hi : r-1 < S.length := by omega
    have hx' : x ∈ S[r-1] := by simpa [row,List.getD_eq_getElem?_getD,hi] using hx
    exact ⟨hu ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem hi,hx'⟩,(slot_time full.2.1 hi hx').trans (by omega)⟩
  have inc {x y} (hx : x ∈ U) (hy : y ∈ U) (h : p x y) : τ x < τ y := by
    obtain ⟨i,hi,hx'⟩ := loc hx; obtain ⟨j,hj,hy'⟩ := loc hy
    change localTime S x < localTime S y;rw [slot_time full.2.1 hi hx',slot_time full.2.1 hj hy'];exact Nat.succ_lt_succ (full.2.2.2 i j hi hj x y hx' hy' h)
  let old := priorityPrefix pri k
  let newL := priorityPrefix pri (k+1)
  have len : pri.length = U.card := by rw [← hl.2.1,List.toFinset_card_of_nodup hl.1]
  have ki : k < pri.length := by omega
  let j := pri[k]
  have neweq : newL = insert j old := by change (pri.take (k+1)).toFinset = _; rw [List.take_succ_eq_append_getElem ki]; ext z; simp only [j,old,priorityPrefix,List.mem_toFinset,List.mem_append,List.mem_singleton,Finset.mem_insert];tauto
  have sub : old ⊆ newL := neweq ▸ Finset.subset_insert _ _
  have newIdeal : IsIdealIn p U newL := by
    let L := newL
    have sub : L ⊆ U := by
      intro x hx; rw [← hl.2.1]; exact List.mem_toFinset.mpr ((List.take_sublist _ _).subset (List.mem_toFinset.mp hx))
    have low {x} (h : x ∈ U) : x ∈ L ↔ pri.idxOf x < k+1 := List.mem_toFinset.trans (List.mem_take_iff_idxOf_lt (List.mem_toFinset.mp (hl.2.1 ▸ h)))
    have ideal : IsIdealIn p U L := ⟨sub,fun y hy x hx h => (low hx).mpr ((hl.2.2 x hx y (sub hy) h).trans ((low (sub hy)).mp hy))⟩
    let early (r : ℕ) := ∀ y ∈ U \ L, τ y < r → y ∈ predCone p (row r)
    exact ideal
  let early (L : Finset (Fin N)) (r : ℕ) := ∀ y ∈ U \ L, τ y < r → y ∈ predCone p (row r)
  let bad (L : Finset (Fin N)) (r t : ℕ) := ∃ x ∈ L, τ x = t ∧ r < t ∧ x ∉ (if r=0 then ext else succCone p (row r))
  have monoEarly {r} (h : early old r) : early newL r := by
    intro y hy; obtain ⟨hU,hnot⟩ := Finset.mem_sdiff.mp hy;exact h y (Finset.mem_sdiff.mpr ⟨hU,fun ho => hnot (sub ho)⟩)
  dsimp only; intro hs
  by_cases ready : if s=0 then newL ⊆ ext else Separates p S newL s
  · exact ⟨s,le_rfl,hs,ready,(by intro impossible; omega),(by intro impossible; omega)⟩
  let desc (r : ℕ) := if r=0 then ext else succCone p (row r)
  have oldIdeal : IsIdealIn p U old := by
    have oldSub := sub.trans newIdeal.1
    refine ⟨oldSub,?_⟩
    intro y hy x hx h
    have low {z} (hz : z ∈ U) : z ∈ old ↔ pri.idxOf z < k := List.mem_toFinset.trans (List.mem_take_iff_idxOf_lt (List.mem_toFinset.mp (hl.2.1 ▸ hz)))
    exact (low hx).mpr ((hl.2.2 x hx y (oldSub hy) h).trans ((low (oldSub hy)).mp hy))
  have startsOK : s ≤ S.length ∧ early old s ∧ ∀ x ∈ old, s < τ x → x ∈ desc s := by
    by_cases eq : s=0
    · subst s; simp only [if_pos rfl] at hs
      refine ⟨by omega,fun y hy hlt => False.elim (Nat.not_lt_zero _ hlt),fun x hx _ => by simpa [desc] using hs hx⟩
    · rw [if_neg eq] at hs
      exact ⟨hs.2.2.1,(by have v := hs.2.2.2.1; rw [hu] at v; exact v),by simpa only [desc,if_neg eq] using hs.2.2.2.2⟩
  have sb := startsOK.1
  have earlyS := startsOK.2.1
  have lateS := startsOK.2.2
  have jnew : j ∈ newL := by rw [neweq]; exact Finset.mem_insert_self _ _
  have jOld : j ∉ old := by
    have ji : pri.idxOf j = k := by simpa [j] using hl.1.idxOf_getElem k ki
    intro h
    have low : pri.idxOf j < k := (List.mem_take_iff_idxOf_lt
      (show j ∈ pri from List.getElem_mem ki)).mp (List.mem_toFinset.mp h)
    omega
  have cause : s < τ j ∧ j ∉ desc s := by
    by_contra missing
    apply ready
    by_cases zero : s=0
    · rw [if_pos zero]
      intro x hx
      rcases Finset.mem_insert.mp (neweq ▸ hx) with eq | oldX
      · subst x
        have positive := span (newIdeal.1 jnew)
        have hit : j ∈ desc s := by
          by_contra no
          exact missing ⟨by omega,no⟩
        simpa [desc,row,zero] using hit
      · have cover : old ⊆ ext := by simpa [zero] using hs
        exact cover oldX
    · rw [if_neg zero]
      refine ⟨hu ▸ newIdeal,by omega,sb,hu ▸ monoEarly earlyS,?_⟩
      intro x hx later
      rcases Finset.mem_insert.mp (neweq ▸ hx) with eq | oldX
      · subst x
        have hit : j ∈ desc s := by
          by_contra no
          exact missing ⟨later,no⟩
        simpa [desc,row,zero] using hit
      · simpa [desc,row,zero] using lateS x oldX later
  let spare (r : ℕ) := ∃ e ∈ row r, ∀ y ∈ U \ old, ¬p y e
  let cand := (Finset.Icc s S.length).filter fun r => early old r ∧ (r=s ∨ τ j ≤ r ∧ spare r)
  have starts : s ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,sb⟩,earlyS,Or.inl rfl⟩
  let r := cand.max' ⟨s,starts⟩
  have mem := Finset.mem_filter.mp (cand.max'_mem ⟨s,starts⟩)
  have range : s ≤ r ∧ r ≤ S.length := Finset.mem_Icc.mp mem.1
  have er : early old r := mem.2.1
  have late : ∀ z ∈ newL, r < τ z → z ∈ desc r := by
    intro z hz hzr; by_contra hbad
    have ex : ∃ t, bad newL r t := ⟨τ z,z,hz,rfl,hzr,hbad⟩
    let t := Nat.find ex
    have hit : bad newL r t := Nat.find_spec ex
    have least (v) (h : v<t) : ¬bad newL r v := Nat.find_min ex h
    obtain ⟨x,hx,timeX,rt,nx⟩ := hit
    have rangeR := range.2
    have tt : t ≤ S.length := timeX ▸ (span (newIdeal.1 hx)).2
    have same : early old t ∧ τ j ≤ t := by
      by_cases eq : r=s
      · have xj : x=j := by
          rcases Finset.mem_insert.mp (neweq ▸ hx) with h|ho
          · exact h
          · exact False.elim (nx (eq ▸ lateS x ho (show s < τ x by omega)))
        have enew := advance p hp U pri hl S norm (k+1) r t ext up rangeR rt (monoEarly er) ⟨x,hx,timeX,rt,nx⟩ least
        refine ⟨?_,by simpa [← xj,timeX]⟩
        intro y hy hyt
        apply enew y _ hyt
        obtain ⟨hyU,hno⟩ := Finset.mem_sdiff.mp hy
        refine Finset.mem_sdiff.mpr ⟨hyU,?_⟩
        change y ∉ newL
        rw [neweq];simp only [Finset.mem_insert,not_or];exact ⟨fun e => hyt.ne (e ▸ xj ▸ timeX),hno⟩
      · have jr := (mem.2.2.resolve_left eq).1
        have xo : x ∈ old := (Finset.mem_insert.mp (neweq ▸ hx)).resolve_left (fun e => by rw [e] at timeX;omega)
        refine ⟨advance p hp U pri hl S norm k r t ext up rangeR rt er ⟨x,xo,timeX,rt,nx⟩ ?_,by omega⟩
        rintro v hv ⟨w,hw,tw,rw',hn⟩; exact least v hv ⟨w,sub hw,tw,rw',hn⟩
    have free : spare t := by
      refine ⟨x,timeX ▸ atRow (newIdeal.1 hx),?_⟩
      intro y hy hyx
      obtain ⟨hyU,notOld⟩ := Finset.mem_sdiff.mp hy
      have toIdx {v} (hv : v ∈ U) (u : ℕ) : v ∈ priorityPrefix pri u ↔ pri.idxOf v < u := List.mem_toFinset.trans (List.mem_take_iff_idxOf_lt (List.mem_toFinset.mp (hl.2.1 ▸ hv)))
      have xx := (toIdx (newIdeal.1 hx) (k+1)).mp hx
      have yx := hl.2.2 y hyU x (newIdeal.1 hx) hyx
      exact notOld ((toIdx hyU k).mpr (by omega))
    have tm : t ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,tt⟩,same.1,Or.inr ⟨same.2,free⟩⟩
    exact rt.not_ge (cand.le_max' _ tm)
  refine ⟨r,range.1,?_,?_,(fun h => ((mem.2.2.resolve_left h.ne').2)),?_⟩
  · by_cases eq : r=0
    · rw [if_pos eq];intro x hx
      have h := late x (sub hx) (by have := span (oldIdeal.1 hx);omega); simpa [desc,eq] using h
    · rw [if_neg eq]; exact ⟨hu ▸ oldIdeal,by omega,range.2,hu ▸ er,fun x hx h => by simpa only [desc,if_neg eq] using late x (sub hx) h⟩
  · by_cases eq : r=0
    · rw [if_pos eq];intro x hx
      have h := late x hx (by have := span (newIdeal.1 hx);omega);simpa [desc,eq] using h
    · rw [if_neg eq];exact ⟨hu ▸ newIdeal,by omega,range.2,hu ▸ monoEarly er,by simpa only [desc,if_neg eq] using late⟩

  · intro moved
    exact ⟨j,Finset.mem_sdiff.mpr ⟨jnew,jOld⟩,cause.1,
      (mem.2.2.resolve_left moved.ne').1,cause.2⟩

