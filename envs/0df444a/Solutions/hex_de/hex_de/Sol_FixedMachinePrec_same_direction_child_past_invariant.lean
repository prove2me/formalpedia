-- Prove2me | solution 1 for FixedMachinePrec.same_direction_child_past_invariant
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T13:09:07.314945+00:00
-- url     : https://prove2.me/submissions/04444f66-5baf-46fb-950e-ae44be6aeef6

import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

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



theorem solution {N m : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p)
    (S : List (Finset (Fin N))) (hs : IsFullSchedule p m Finset.univ S)
    (a t b : ℕ) (hat : a ≤ t) (htb : t < b) (ht : 1 ≤ t) (ht' : t ≤ S.length)
    (W carry injection low : Finset (Fin N)) :
    let τ := localTime S
    let row := fun r => S.getD (r-1) ∅
    (∀ x, x ∈ W ↔ a < τ x ∧ τ x < b) →
    (∀ x ∈ carry, ∀ y, p x y → y ∈ carry) →
    (∀ x ∈ carry, τ x ≤ a → x ∈ weakPredCone p (row a)) →
    (∀ x ∈ injection, a < τ x) →
    (∀ x ∈ W, x ∈ carry ∪ injection → x ∉ low) →
    (∀ x ∈ W, x ∉ low → τ x < t → x ∈ predCone p (row t)) →
    (0 < a → a < t → ∃ j ∈ W, τ j ≤ t ∧ j ∉ succCone p (row a) ∧
      (∀ z ∈ W, p z j → z ∈ succCone p (row a)) ∧
      (∀ y ∈ row a ∩ carry, ¬IsFullSchedule p m Finset.univ (swapJobs S j y))) →
    ∀ x ∈ carry ∪ injection, τ x ≤ t → x ∈ weakPredCone p (row t) := by
  classical
  let τ := localTime S
  let row := fun r => S.getD (r-1) ∅
  dsimp only
  intro domain upset oldPast injectionFuture high earlier first x qualified when
  change τ x ≤ t at when
  have locate (z : Fin N) : ∃ (i : ℕ) (hi : i < S.length), z ∈ S[i] := by
    apply location
    rw [show unionSlots S = Finset.univ from hs.2.2.1];simp
  have span (z : Fin N) : 0 < τ z ∧ τ z ≤ S.length := by
    obtain ⟨i,hi,hz⟩ := locate z
    have e : τ z = i+1 := slot_time hs.2.1 hi hz; omega
  have atTime (z : Fin N) : z ∈ row (τ z) := by
    obtain ⟨i,hi,hz⟩ := locate z
    have e : τ z = i+1 := slot_time hs.2.1 hi hz;simpa [row,e,List.getD_eq_getElem?_getD,hi] using hz
  have timeAt {r z} (lo : 1 ≤ r) (hi : r ≤ S.length) (h : z ∈ row r) : τ z = r := by
    have i : r-1 < S.length := by omega
    have mem : z ∈ S[r-1] := by simpa [row,List.getD_eq_getElem?_getD,i] using h
    exact (slot_time hs.2.1 i mem).trans (by omega)
  have inc {u v} (h : p u v) : τ u < τ v := by
    obtain ⟨i,hi,hu⟩ := locate u;obtain ⟨j,hj,hv⟩ := locate v
    change localTime S u < localTime S v
    rw [slot_time hs.2.1 hi hu,slot_time hs.2.1 hj hv];exact Nat.succ_lt_succ (hs.2.2.2 _ _ hi hj _ _ hu hv h)
  change x ∈ weakPredCone p (row t)
  by_cases xt : τ x = t
  · exact Finset.mem_union_right _ (xt ▸ atTime x)
  by_cases ax : a < τ x
  · have wx := (domain x).mpr ⟨ax,by change τ x < b;omega⟩
    exact Finset.mem_union_left _ (earlier x wx (high x wx qualified) (by change τ x < t;omega))
  have xc : x ∈ carry := (Finset.mem_union.mp qualified).resolve_right (fun h => ax (injectionFuture x h))
  have past := oldPast x xc (Nat.le_of_not_gt ax)
  rcases hat.eq_or_lt with rfl | alt
  · exact past
  have apos : 0 < a := by have := (span x).1; omega
  have boundary (y) (hy : y ∈ row a) (yc : y ∈ carry) : y ∈ predCone p (row t) := by
    obtain ⟨j,wj,jt,noD,preds,deny⟩ := first apos alt
    obtain ⟨aj,jb⟩ := (domain _).mp wj
    have ya := timeAt apos (hat.trans ht') hy
    have before (z) (hz : p z j) : τ z < a := by
      by_contra! az
      by_cases e : τ z = a
      · exact noD (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,e ▸ atTime z,hz⟩)
      · have wz := (domain z).mpr ⟨by change a < τ z;omega,(inc hz).trans jb⟩
        obtain ⟨u,hu,huz⟩ := (Finset.mem_filter.mp (preds z wz hz)).2
        exact noD (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,hp.2 _ _ _ huz hz⟩)
    obtain ⟨z,hyz,zj⟩ : ∃ z, p y z ∧ τ z ≤ τ j := by
      by_contra! none
      apply deny y (Finset.mem_inter.mpr ⟨hy,yc⟩)
      apply exchange_ok hs (Finset.mem_univ j) (Finset.mem_univ y) (show τ y < τ j from ya ▸ aj)
      · intro z _ h;exact (show τ z < τ y from ya ▸ before z h)
      · intro z _ h;exact none z h
    have zt : τ z ≤ t := zj.trans jt
    by_cases e : τ z = t
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,e ▸ atTime z,hyz⟩
    · have wz := (domain z).mpr ⟨ya ▸ inc hyz,zt.trans_lt htb⟩
      have hc := earlier z wz (high z wz (Finset.mem_union_left _ (upset y yc z hyz))) (lt_of_le_of_ne zt e)
      obtain ⟨q,hq,hzq⟩ := (Finset.mem_filter.mp hc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,hq,hp.2 _ _ _ hyz hzq⟩
  apply Finset.mem_union_left
  rcases Finset.mem_union.mp past with prev | same
  · obtain ⟨y,hy,hxy⟩ := (Finset.mem_filter.mp prev).2
    obtain ⟨z,hz,hyz⟩ := (Finset.mem_filter.mp (boundary y hy (upset x xc y hxy))).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,hp.2 _ _ _ hxy hyz⟩
  · exact boundary x same xc
