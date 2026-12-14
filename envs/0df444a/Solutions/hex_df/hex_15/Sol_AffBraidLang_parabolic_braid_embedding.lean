-- Prove2me | solution 1 for AffBraidLang.parabolic_braid_embedding
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T12:46:53.782592+00:00
-- url     : https://prove2.me/submissions/c3cd7c17-44cb-484c-a596-2567886d55b3

import Definitions.hex_aa.hex_25.Def_AffBraidLang_core

open AffBraidLang

theorem solution : ¬ (∀ (n : ℕ) [inst : NeZero n],
    ∃ f : BraidOrd n →* AffBraid (n + 1), Function.Injective f ∧
      ∀ i : Fin n, f (genOrd n i) = gen (n + 1) ⟨i.val + 1, by omega⟩) := by
  intro H
  obtain ⟨f, hf, hgen⟩ := H 2
  -- In `AffBraid 3` the relator set wrongly contains `commRel 3 2 1` (since `1 ≠ 2` and
  -- `1 ≠ 2 + 1 = 0` in `Fin 3`), so `σ₁` and `σ₂` commute.
  have hcomm : gen (2 + 1) ⟨2, by omega⟩ * gen (2 + 1) ⟨1, by omega⟩ =
      gen (2 + 1) ⟨1, by omega⟩ * gen (2 + 1) ⟨2, by omega⟩ := by
    have hmem : commRel (2 + 1) ⟨2, by omega⟩ ⟨1, by omega⟩ ∈
        Subgroup.normalClosure (affBraidRels (2 + 1)) :=
      Subgroup.subset_normalClosure ((Set.mem_union _ _ _).mpr
        (Or.inr ⟨⟨2, by omega⟩, ⟨1, by omega⟩, by decide, by decide, rfl⟩))
    have h := (QuotientGroup.eq_one_iff _).mpr hmem
    simp only [commRel, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h
    exact mul_inv_eq_one.mp h
  -- The braid relation `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` holds in `AffBraid 3`.
  have hbr : gen (2 + 1) ⟨1, by omega⟩ * gen (2 + 1) ⟨2, by omega⟩ * gen (2 + 1) ⟨1, by omega⟩ =
      gen (2 + 1) ⟨2, by omega⟩ * gen (2 + 1) ⟨1, by omega⟩ * gen (2 + 1) ⟨2, by omega⟩ := by
    have hmem : braidRel (2 + 1) ⟨1, by omega⟩ ∈
        Subgroup.normalClosure (affBraidRels (2 + 1)) :=
      Subgroup.subset_normalClosure ((Set.mem_union _ _ _).mpr
        (Or.inl ⟨⟨1, by omega⟩, rfl⟩))
    have h := (QuotientGroup.eq_one_iff _).mpr hmem
    have h12 : ((⟨1, by omega⟩ : Fin (2 + 1)) + 1) = ⟨2, by omega⟩ := by decide
    simp only [braidRel, h12, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h
    exact mul_inv_eq_one.mp h
  -- Hence `σ₁ = σ₂` in `AffBraid 3`.
  have hab : gen (2 + 1) ⟨1, by omega⟩ = gen (2 + 1) ⟨2, by omega⟩ := by
    set a := gen (2 + 1) ⟨1, by omega⟩
    set b := gen (2 + 1) ⟨2, by omega⟩
    have h3 : a * a * b = a * b * b :=
      calc a * a * b = a * (a * b) := mul_assoc _ _ _
        _ = a * (b * a) := by rw [hcomm]
        _ = a * b * a := (mul_assoc _ _ _).symm
        _ = b * a * b := hbr
        _ = a * b * b := by rw [hcomm]
    exact mul_left_cancel (mul_right_cancel h3)
  -- So `f` identifies the two generators of `BraidOrd 2`.
  have e : f (genOrd 2 0) = f (genOrd 2 1) := by
    rw [hgen 0, hgen 1]
    exact hab
  have e' : genOrd 2 0 = genOrd 2 1 := hf e
  -- But `BraidOrd 2 = B₃` maps onto `S₃` with `σ₁ ↦ (0 1)`, `σ₂ ↦ (1 2)`.
  let g : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, Equiv.swap 1 2]
  have hker : Subgroup.normalClosure (ordBraidRels 2) ≤ (FreeGroup.lift g).ker := by
    refine Subgroup.normalClosure_le_normal ?_
    intro r hr
    simp only [ordBraidRels, Set.mem_union, Set.mem_setOf_eq] at hr
    rcases hr with ⟨i, hi, rfl⟩ | ⟨i, j, hij, _⟩
    · fin_cases i
      · rw [SetLike.mem_coe, MonoidHom.mem_ker]
        simp [braidRelOrd, g, FreeGroup.lift_apply_of]
        decide
      · exact absurd (by decide) hi
    · exact absurd hij (by have := j.isLt; omega)
  let φ : BraidOrd 2 →* Equiv.Perm (Fin 3) := QuotientGroup.lift _ (FreeGroup.lift g) hker
  have hφ : ∀ i, φ (genOrd 2 i) = g i := fun i => by
    simp [φ, genOrd, FreeGroup.lift_apply_of]
  have h := congrArg φ e'
  rw [hφ, hφ] at h
  exact absurd h (by decide)
