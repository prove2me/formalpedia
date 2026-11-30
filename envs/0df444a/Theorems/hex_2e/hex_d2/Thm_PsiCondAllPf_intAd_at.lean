-- Prove2me | Theorems.hex_2e.hex_d2.Thm_PsiCondAllPf_intAd_at
-- name    : PsiCondAllPf.intAd_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:27:02.725942+00:00
-- url     : https://prove2.me/theorems/2ed28738-8a63-534f-bf82-adeb1f96f98a
-- title:
--   Psi Cond All Pf: int Ad at
-- statement:
--   The Psi Cond All Pf construction uses the int Ad at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L17-L20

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

theorem PsiCondAllPf.intAd_at {a : Af F} (h : a ∈ Formalism.UG.intAd F) (w : HeightOneSpectrum (𝓞 F)) :
    a w ∈ w.adicCompletionIntegers F := by sorry
