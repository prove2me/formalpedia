-- Prove2me | Theorems.hex_13.hex_e1.Thm_PsiCondAllPf_exists_diff_not_mem
-- name    : PsiCondAllPf.exists_diff_not_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:37:32.644058+00:00
-- url     : https://prove2.me/theorems/13e1bcfb-8f7f-5d88-bbbd-3e6c00f8a0b7
-- title:
--   Psi Cond All Pf: exists diff not mem
-- statement:
--   The Psi Cond All Pf construction uses the exists diff not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L22-L26

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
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
variable {F : Type} [Field F] [NumberField F]

theorem PsiCondAllPf.exists_diff_not_mem (v : HeightOneSpectrum (𝓞 F)) (hun : Algebra.IsUnramifiedAt ℤ v.asIdeal) :
    ∃ d ∈ differentIdeal ℤ (𝓞 F), d ∉ v.asIdeal := by sorry
