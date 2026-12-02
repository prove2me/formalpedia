-- Prove2me | solution 1 for GlobalTheory.exists_toNat_addVal_algebraMap_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:43:32.020056+00:00
-- url     : https://prove2.me/submissions/fd5103b7-4fa5-43e5-a4c6-8ada468656fd

import Definitions.hex_1e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationAlgebraMapEq
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Mathlib
import Mathlib.Tactic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsDiscreteValuationRing
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra O O'] [IsLocalHom (algebraMap O O')] (hinj : Function.Injective (algebraMap O O')) :
    ∃ e : ℕ, e ≠ 0 ∧ ∀ x : O,
      (addVal O' (algebraMap O O' x)).toNat = e * (addVal O x).toNat  := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨ϖ', hϖ'⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have hne : algebraMap O O' ϖ ≠ 0 := (map_ne_zero_iff _ hinj).2 hϖ.ne_zero
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hϖ'
  have he : e ≠ 0 := by
    intro h0
    rw [h0, pow_zero, mul_one] at hu
    have hun : IsUnit (algebraMap O O' ϖ) := by rw [hu]; exact u.isUnit
    exact hϖ.not_isUnit (IsLocalHom.map_nonunit _ hun)
  refine ⟨e, he, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx
    simp
  · obtain ⟨m, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
    have h1 : addVal O x = (m : ℕ∞) := IsDiscreteValuationRing.addVal_def x v hϖ m hv
    have h2 : addVal O' (algebraMap O O' x) = ((e * m : ℕ) : ℕ∞) := by
      refine IsDiscreteValuationRing.addVal_def _ (Units.map (algebraMap O O' : O →* O') v * u ^ m) hϖ' (e * m) ?_
      rw [hv, map_mul, map_pow, hu]
      simp only [Units.val_mul, Units.coe_map, Units.val_pow_eq_pow_val, mul_pow, pow_mul, MonoidHom.coe_coe]
      ring
    rw [h1, h2]
    simp

