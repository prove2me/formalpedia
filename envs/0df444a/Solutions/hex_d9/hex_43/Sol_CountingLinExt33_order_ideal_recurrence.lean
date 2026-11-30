-- Prove2me | solution 1 for CountingLinExt33.order_ideal_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T07:14:21.172701+00:00
-- url     : https://prove2.me/submissions/5827e510-1d75-4f73-9a45-6734d0d2d18d

import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main
open CountingLinExt33

private abbrev Extensions {n : ℕ} (P : PartialOrder (Fin n)) (I : Finset (Fin n)) (m : ℕ) :=
  {e : I ≃ Fin m // ∀ a b : I, P.lt a.1 b.1 → e a < e b}

private theorem mem_maximums {n : ℕ} (P : PartialOrder (Fin n)) (I : Finset (Fin n))
    (v : Fin n) : v ∈ maxElems P I ↔ v ∈ I ∧ ∀ w ∈ I, ¬ P.lt v w := by
  classical
  simp [maxElems]

private theorem induced_ext_empty {n : ℕ} (P : PartialOrder (Fin n)) :
    inducedExtensionCount P ∅ = 1 := by
  change Nat.card (Extensions P ∅ 0) = 1
  apply Nat.card_eq_one_iff_exists.2
  let e : (∅ : Finset (Fin n)) ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  refine ⟨⟨e, fun a => isEmptyElim a⟩, fun s => ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  exact fun a => isEmptyElim a

private theorem induced_ext_univ {n : ℕ} (P : PartialOrder (Fin n)) :
    inducedExtensionCount P Finset.univ = extensionCount P := by
  classical
  let all : Finset (Fin n) := Finset.univ
  let inclusion : all ≃ Fin n := Equiv.subtypeUnivEquiv (Finset.mem_univ)
  let ranks : Fin all.card ≃o Fin (Fintype.card (Fin n)) := Fin.castOrderIso Finset.card_univ
  change Nat.card (Extensions P all all.card) = Nat.card ↥(@FCP.Order.LinearExtensions _ _ P)
  let map : (all ≃ Fin all.card) ≃ (Fin n ≃ Fin (Fintype.card (Fin n))) :=
    Equiv.equivCongr inclusion ranks.toEquiv
  apply Nat.card_congr
  apply Equiv.subtypeEquiv map
  intro e
  change (∀ a b : all, P.lt a.1 b.1 → e a < e b) ↔
    map e ∈ @FCP.Order.LinearExtensions (Fin n) _ P
  constructor
  · intro he x y hxy
    rcases @lt_or_eq_of_le _ P x y hxy with hlt | rfl
    · exact ranks.monotone (he ⟨x, Finset.mem_univ x⟩ ⟨y, Finset.mem_univ y⟩ hlt).le
    · exact le_rfl
  · intro he a b hab
    obtain ⟨hle, hnle⟩ := (P.lt_iff_le_not_ge a.1 b.1).1 hab
    have h : e a ≤ e b := ranks.le_iff_le.1 (he a.1 b.1 hle)
    exact lt_of_le_of_ne h (fun h => hnle (congrArg Subtype.val (e.injective h) ▸ P.le_refl a.1))

private noncomputable def lastVertex {n m : ℕ} (P : PartialOrder (Fin n))
    (I : Finset (Fin n)) (e : Extensions P I (m+1)) : maxElems P I := by
  classical
  let a := e.1.symm (Fin.last m)
  refine ⟨a.1, (mem_maximums P I a.1).2 ⟨a.2, ?_⟩⟩
  intro b hb hab
  have hlt := e.2 a ⟨b, hb⟩ hab
  have he : e.1 a = Fin.last m := e.1.apply_symm_apply _
  rw [he] at hlt
  exact (Fin.not_lt.2 (Fin.le_last _)) hlt

private noncomputable def eraseLastEquiv {n m : ℕ} (P : PartialOrder (Fin n))
    (I : Finset (Fin n)) (hI : I.card = m + 1) (v : maxElems P I) :
    {e : Extensions P I (m+1) // lastVertex P I e = v} ≃
      Extensions P (I.erase v.1) m := by
  classical
  let a : I := ⟨v.1, ((mem_maximums P I v.1).1 v.2).1⟩
  let lift (x : I.erase v.1) : I := ⟨x.1, Finset.mem_of_mem_erase x.2⟩
  have herase : (I.erase v.1).card = m := by
    rw [Finset.card_erase_of_mem a.2, hI]
    omega
  have last_iff (e : Extensions P I (m+1)) :
      lastVertex P I e = v ↔ e.1 a = Fin.last m := by
    constructor
    · intro h
      have h' : e.1.symm (Fin.last m) = a := Subtype.ext (congrArg (fun u : maxElems P I => u.val) h)
      rw [← h', e.1.apply_symm_apply]
    · intro h
      apply Subtype.ext
      change (e.1.symm (Fin.last m)).val = a.val
      rw [← h, e.1.symm_apply_apply]
  let source := {e : Extensions P I (m+1) // lastVertex P I e = v}
  let restrict (e : source) (x : I.erase v.1) : Fin m :=
    ⟨(e.1.1 (lift x)).val, by
      have hne : e.1.1 (lift x) ≠ Fin.last m := fun h =>
        (Finset.ne_of_mem_erase x.2) (congrArg Subtype.val (e.1.1.injective
          (h.trans ((last_iff e.1).1 e.2).symm)))
      have hlt := lt_of_le_of_ne (Fin.le_last (e.1.1 (lift x))) hne
      exact hlt⟩
  let drop (e : source) : Extensions P (I.erase v.1) m := by
    have hi : Function.Injective (restrict e) := by
      intro x y h
      have hσ : e.1.1 (lift x) = e.1.1 (lift y) := Fin.ext (congrArg (fun j : Fin m => j.val) h)
      exact Subtype.ext (congrArg (fun u : I => u.val) (e.1.1.injective hσ))
    have heq : Fintype.card ↥(I.erase v.1) = Fintype.card (Fin m) := by rw [Fintype.card_coe, herase, Fintype.card_fin]
    refine ⟨Equiv.ofBijective (restrict e)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨hi, heq⟩), ?_⟩
    intro x y h
    exact e.1.2 (lift x) (lift y) h
  have drop_apply (e : source) (x : I.erase v.1) :
      ((drop e).1 x).castSucc = e.1.1 (lift x) := rfl
  let extend (e : Extensions P (I.erase v.1) m) (x : I) : Fin (m+1) :=
    if h : x.1 = v.1 then Fin.last m
    else (e.1 ⟨x.1, Finset.mem_erase.2 ⟨h, x.2⟩⟩).castSucc
  have extend_lift (e : Extensions P (I.erase v.1) m) (x : I.erase v.1) :
      extend e (lift x) = (e.1 x).castSucc := by simp [extend, lift, Finset.ne_of_mem_erase x.2]
  have extend_last (e : Extensions P (I.erase v.1) m) :
      extend e a = Fin.last m := dif_pos rfl
  have decompose (x : I) : x = a ∨ ∃ y, lift y = x := by
    by_cases hx : x.1 = v.1
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr ⟨⟨x.1, Finset.mem_erase.2 ⟨hx, x.2⟩⟩, rfl⟩
  let append (e : Extensions P (I.erase v.1) m) : source := by
    have hi : Function.Injective (extend e) := by
      intro x y h
      rcases decompose x with rfl | ⟨x, rfl⟩ <;> rcases decompose y with rfl | ⟨y, rfl⟩
      · rfl
      · rw [extend_last, extend_lift] at h
        exact (Fin.ne_of_lt (Fin.castSucc_lt_last (e.1 y)) h.symm).elim
      · rw [extend_lift, extend_last] at h
        exact (Fin.ne_of_lt (Fin.castSucc_lt_last (e.1 x)) h).elim
      · rw [extend_lift, extend_lift] at h
        exact congrArg lift (e.1.injective (Fin.castSucc_injective _ h))
    have heq : Fintype.card ↥I = Fintype.card (Fin (m+1)) := by simp [hI]
    let e' := Equiv.ofBijective (extend e) ((Fintype.bijective_iff_injective_and_card _).2 ⟨hi, heq⟩)
    have hlt : ∀ x y : I, P.lt x.1 y.1 → e' x < e' y := by
      intro x y hxy
      change extend e x < extend e y
      rcases decompose x with rfl | ⟨x, rfl⟩
      · exact (((mem_maximums P I v.1).1 v.2).2 y.1 y.2 hxy).elim
      · rcases decompose y with rfl | ⟨y, rfl⟩
        · rw [extend_lift, extend_last]
          exact Fin.castSucc_lt_last _
        · rw [extend_lift, extend_lift]
          exact Fin.castSucc_lt_castSucc_iff.2 (e.2 x y hxy)
    exact ⟨⟨e', hlt⟩, (last_iff ⟨e', hlt⟩).2 (extend_last e)⟩
  refine ⟨drop, append, ?_, ?_⟩
  · intro e
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change extend (drop e) x = e.1.1 x
    rcases decompose x with rfl | ⟨x, rfl⟩
    · rw [extend_last, (last_iff e.1).1 e.2]
    · rw [extend_lift, drop_apply]
  · intro e
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply Fin.castSucc_injective m
    rw [drop_apply]
    exact extend_lift e x

private theorem induced_ext_recurrence {n : ℕ} (P : PartialOrder (Fin n))
    (I : Finset (Fin n)) (hI : I.Nonempty) :
    inducedExtensionCount P I = ∑ v ∈ maxElems P I, inducedExtensionCount P (I.erase v) := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.2 hI))
  have hm' : I.card = m+1 := hm
  let e := Equiv.sigmaFiberEquiv (lastVertex (m := m) P I)
  let : Fintype (Extensions P I (m+1)) := Fintype.ofFinite _
  let : (v : maxElems P I) →
      Fintype {e : Extensions P I (m+1) // lastVertex P I e = v} := fun _ => Fintype.ofFinite _
  have hc := Fintype.card_congr e
  rw [Fintype.card_sigma] at hc
  have hcount : inducedExtensionCount P I = Nat.card (Extensions P I (m+1)) := by
    change Nat.card (Extensions P I I.card) = _
    rw [hm']
  rw [hcount, Nat.card_eq_fintype_card, ← hc]
  trans ∑ v : maxElems P I, inducedExtensionCount P (I.erase v.1)
  · apply Finset.sum_congr rfl
    intro v _
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (eraseLastEquiv P I hm' v)]
    change Nat.card (Extensions P (I.erase v.1) m) =
      Nat.card (Extensions P (I.erase v.1) (I.erase v.1).card)
    have hv := ((mem_maximums P I v.1).1 v.2).1
    rw [Finset.card_erase_of_mem hv, hm', Nat.add_sub_cancel]
  · exact Finset.sum_coe_sort (s := maxElems P I) (f := fun v => inducedExtensionCount P (I.erase v))

theorem solution (n : ℕ) (P : PartialOrder (Fin n))
    (F : Finset (Fin n) → ℕ) (h0 : F ∅ = 1)
    (hrec : ∀ I : Finset (Fin n), IdealOn P Finset.univ I → I.Nonempty →
      F I = ∑ v ∈ maxElems P I, F (I.erase v)) :
    (∀ I : Finset (Fin n), IdealOn P Finset.univ I → F I = inducedExtensionCount P I) ∧
    F Finset.univ = extensionCount P := by
  classical
  have heq (I : Finset (Fin n)) : IdealOn P Finset.univ I → F I = inducedExtensionCount P I := by
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      intro hI
      by_cases hne : I.Nonempty
      · rw [hrec I hI hne, induced_ext_recurrence P I hne]
        apply Finset.sum_congr rfl
        intro v hv
        obtain ⟨hvI, hmax⟩ := (mem_maximums P I v).1 hv
        refine ih _ (Finset.erase_ssubset hvI) ⟨Finset.subset_univ _, ?_⟩
        intro b hb a ha hab
        obtain ⟨hbv, hbI⟩ := Finset.mem_erase.1 hb
        exact Finset.mem_erase.2 ⟨fun h => hmax b hbI (h ▸ hab), hI.2 b hbI a ha hab⟩
      · have hnil := Finset.not_nonempty_iff_eq_empty.1 hne
        rw [hnil, h0, induced_ext_empty]
  exact ⟨heq, (heq Finset.univ ⟨Finset.Subset.rfl, fun _ _ _ ha _ => ha⟩).trans (induced_ext_univ P)⟩
