-- Prove2me | Theorems.hex_14.hex_13.Thm_PsiCondAllPf_tlin_eq
-- name    : PsiCondAllPf.tlin_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:26:52.093257+00:00
-- url     : https://prove2.me/theorems/1413c95d-b4a8-5fce-881e-afd1e2c0afdc
-- title:
--   Psi Cond All Pf: tlin eq
-- statement:
--   The Psi Cond All Pf construction uses the tlin eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L91-L93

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
variable (I : AutInst)

theorem PsiCondAllPf.tlin_eq (e : I.E) : Formalism.L2.SG.Pf.TypedLoc.tlin I e = PI.ScPsiExists.UnitaryGroupMassFormula.tau I.cm.fixed e := by sorry
