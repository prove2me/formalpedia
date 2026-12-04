-- Prove2me | Theorems.hex_15.hex_6f.Thm_GlobalTheory_RunIn_Check_l1At_monomial
-- name    : GlobalTheory.RunIn.Check.l1At_monomial
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:45.242593+00:00
-- url     : https://prove2.me/theorems/156f1310-85be-572e-ac5f-5bf366619164
-- title:
--   Check: l1 At monomial
-- statement:
--   The Check construction uses the l1 At monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsLawsCoreGamAt.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsLawsCoreGamAt.lean#L42-L45

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.Check
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {K : Type} [Field K] {ι : Type} (σ : K →+* ℂ)

theorem GlobalTheory.RunIn.Check.l1At_monomial (m : ι →₀ ℕ) (a : K) : l1At σ (MvPolynomial.monomial m a) = ‖σ a‖ := by sorry
