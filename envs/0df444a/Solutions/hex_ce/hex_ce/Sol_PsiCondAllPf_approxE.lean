-- Prove2me | solution 1 for PsiCondAllPf.approxE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:38:44.189262+00:00
-- url     : https://prove2.me/submissions/d5d49dcc-88d8-4040-a4d8-e21d6e880026

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
import Theorems.hex_ca.hex_34.Thm_PIW_AdelClassFin_dual_denominator
import Theorems.hex_1f.hex_12.Thm_PIW_AdelClassFin_dual_dense


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.S
open PsiCondAllPf
namespace PsiCondAllPf
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (b : E ⊗[F] Af F) : ∃ x : E, b - Formalism.UG.inclE (F := F) (Af F) x ∈ IntAf F E := by
  obtain ⟨m, hm, hmb⟩ := PIW.AdelClassFin.dual_denominator F E b
  obtain ⟨a, r', hr', hr⟩ := PIW.AdelClassFin.dual_dense F E m hm _ hmb
  refine ⟨(m : E)⁻¹ * (a : E), ?_⟩
  have hmi : Formalism.UG.inclE (F := F) (Af F) ((m : E)⁻¹) * (m : E ⊗[F] Af F) = 1 := by
    rw [← map_natCast (Formalism.UG.inclE (F := F) (Af F)) m, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), map_one]
  have e : b - Formalism.UG.inclE (F := F) (Af F) ((m : E)⁻¹ * (a : E)) = r' := by
    rw [map_mul]
    linear_combination (Formalism.UG.inclE (F := F) (Af F) ((m : E)⁻¹)) * hr - (b - r') * hmi
  rw [e]; exact hr'
end PsiCondAllPf
