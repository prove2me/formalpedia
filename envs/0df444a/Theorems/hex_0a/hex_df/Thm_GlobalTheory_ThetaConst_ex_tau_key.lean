-- Prove2me | Theorems.hex_0a.hex_df.Thm_GlobalTheory_ThetaConst_ex_tau_key
-- name    : GlobalTheory.ThetaConst.ex_tau_key
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:18:13.966806+00:00
-- url     : https://prove2.me/theorems/0adf0e1a-444f-56e8-8107-93775b46fc7c
-- title:
--   Theta Const: ex tau key
-- statement:
--   The Theta Const construction uses the ex tau key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsTauZeroNonzeroAll.lean#L264-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsTauZeroNonzeroAll.lean#L264-L274

import Mathlib
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLevWithGeometric
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_07.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardLevGrpAndSpan
import Definitions.hex_07.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsEtaRuleExistsUniqueMemSec
import Definitions.hex_ca.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShiftNullValNeZero
import Definitions.hex_c0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfEvalGridEqZeroOfTotalDegreeLe
import Definitions.hex_9b.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsTauZeroNonzeroAll
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaConst
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.EtaForm
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.ShFam GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c}
variable {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ} {Z : Comp Xo c}

theorem GlobalTheory.ThetaConst.ex_tau_key (m : ℕ) :
    (8 • fun i => (ex Dw 0 m i : ℤ)) + m • (4 : ℤ) • keyEx Dw =
      exOf Dw ((8 * (m : ℤ)) • hodgeWt Dw + parWt Dw fun _ => 4 * (m : ℤ)) 0 := by sorry
