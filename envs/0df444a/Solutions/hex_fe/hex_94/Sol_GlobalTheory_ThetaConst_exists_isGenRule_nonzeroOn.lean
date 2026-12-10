-- Prove2me | solution 1 for GlobalTheory.ThetaConst.exists_isGenRule_nonzeroOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T06:07:46.982406+00:00
-- url     : https://prove2.me/submissions/8774ab06-c8d8-4b0c-ab9c-9aca72584971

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
import Theorems.hex_8e.hex_ed.Thm_GlobalTheory_ThetaConst_existsUnique_isTauRule
import Theorems.hex_f7.hex_d3.Thm_GlobalTheory_ThetaConst_IsTauRule_tauValAt_evR
import Theorems.hex_ed.hex_26.Thm_GlobalTheory_ThetaConst_tested_genFr
import Theorems.hex_f1.hex_14.Thm_GlobalTheory_ThetaConst_exists_gen_val_ne_zero
import Theorems.hex_08.hex_b6.Thm_GlobalTheory_Reg_genFrEx_and_genFromTest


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
namespace GlobalTheory.ThetaConst
theorem _root_.solution {R : ℕ} (hR : Odd R) (h1 : 1 < R) (hM : R ^ 4 ∣ l.M) {n : ℕ} (x₀ : Fin n → Dw.La)
    (Z : Comp Xo c) : ∃ u f, IsGenRule Xo c R x₀ u f ∧ NonzeroOn Z f := by
  have h := (Reg.genFrEx_and_genFromTest E H Dw l Xo c).1
  obtain ⟨u, hu⟩ := exists_gen_val_ne_zero hR h1 hM x₀ (genFr h Z)
  obtain ⟨f, hf, -⟩ := existsUnique_isTauRule Xo c (fun _ : Unit => 1) (fun _ => shiftFam R x₀ u) hR hM
  exact ⟨u, f, hf, hu _ (hf.tauValAt_evR hR (tested_genFr h Z))⟩
end GlobalTheory.ThetaConst
