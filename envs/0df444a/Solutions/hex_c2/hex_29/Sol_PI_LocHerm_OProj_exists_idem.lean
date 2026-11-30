-- Prove2me | solution 1 for PI.LocHerm.OProj.exists_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:02:09.436808+00:00
-- url     : https://prove2.me/submissions/bd2d4c3f-e4f1-49ec-b810-650cdfbb4dd5

import Mathlib
import Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
import Definitions.hex_1a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_ProjOfFreeIdem
import Theorems.hex_27.hex_34.Thm_PI_LocHerm_SlopeTestRemainingChoices_mem_O_of_quad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.OProj
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace PI.LocHerm.OProj
theorem _root_.solution [CharZero F] (L : LocE F E) (θ : E) (hc : L.cj θ = -θ) (D : F)
    (hD : θ * θ = algebraMap F E D) (s : F) (hs : s * s = D) (hD0 : D ≠ 0) :
    ∃ e : E, e ∈ L.O ∧ e * e = e ∧ L.cj e = 1 - e := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hD0 (by rw [← hs, mul_zero])
  obtain ⟨c, hc2'⟩ : ∃ c : F, c * 2 = 1 := ⟨2⁻¹, inv_mul_cancel₀ two_ne_zero⟩
  obtain ⟨t, ht'⟩ : ∃ t : F, t * t * D = 1 := ⟨s⁻¹, by
    rw [← hs]; field_simp⟩
  have hc2 : algebraMap F E c * 2 = 1 := by
    rw [← map_ofNat (algebraMap F E) 2, ← map_mul, hc2', map_one]
  have ht : algebraMap F E t * algebraMap F E t * algebraMap F E D = 1 := by
    rw [← map_mul, ← map_mul, ht', map_one]
  refine ⟨algebraMap F E c * (1 + algebraMap F E t * θ), ?_, ?_, ?_⟩
  · refine PI.LocHerm.SlopeTestRemainingChoices.mem_O_of_quad L _ 1 0 ?_
    rw [show ((1 : 𝒪[F]) : F) = 1 from rfl, show ((0 : 𝒪[F]) : F) = 0 from rfl, map_one,
      map_zero]
    linear_combination algebraMap F E c ^ 2 * algebraMap F E t ^ 2 * hD
      + algebraMap F E c ^ 2 * ht + (1 + algebraMap F E t * θ) * algebraMap F E c * hc2
  · linear_combination algebraMap F E c ^ 2 * algebraMap F E t ^ 2 * hD
      + algebraMap F E c ^ 2 * ht + (1 + algebraMap F E t * θ) * algebraMap F E c * hc2
  · rw [map_mul, map_add, map_one, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hc]
    linear_combination hc2
end PI.LocHerm.OProj
