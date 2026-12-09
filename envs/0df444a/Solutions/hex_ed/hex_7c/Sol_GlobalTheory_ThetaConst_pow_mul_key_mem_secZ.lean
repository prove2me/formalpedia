-- Prove2me | solution 1 for GlobalTheory.ThetaConst.pow_mul_key_mem_secZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:03:36.171822+00:00
-- url     : https://prove2.me/submissions/be54a506-8c6f-4629-9e5e-40a887560578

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
import Theorems.hex_45.hex_da.Thm_GlobalTheory_ThetaConst_pow_mem_secZ
import Theorems.hex_0a.hex_df.Thm_GlobalTheory_ThetaConst_ex_tau_key
import Theorems.hex_11.hex_78.Thm_GlobalTheory_AllWt_mul_mem_secZ
import Theorems.hex_f0.hex_1f.Thm_GlobalTheory_AllWt_secZ_nat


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
namespace GlobalTheory.ThetaConst
theorem _root_.solution {m : ℕ} {K f : Rul Xo c} (hK : K ∈ secZ Xo c ((4 : ℤ) • keyEx Dw))
    (hf : f ∈ sec Xo c 0 m) :
    f ^ 8 * K ^ m ∈ secZ Xo c (exOf Dw ((8 * (m : ℤ)) • hodgeWt Dw + parWt Dw fun _ => 4 * (m : ℤ)) 0) := by
  rw [← secZ_nat] at hf
  exact ex_tau_key (Dw := Dw) m ▸ mul_mem_secZ (pow_mem_secZ hf 8) (pow_mem_secZ hK m)
end GlobalTheory.ThetaConst
