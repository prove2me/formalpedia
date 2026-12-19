-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.chart_eisInt_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T19:11:17.064889+00:00
-- url     : https://prove2.me/submissions/6c34ee76-deca-41d4-a673-aa16dbd954b3

import Definitions.hex_36.hex_76.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ContDiffOnOfContDiffAtOne
import Definitions.hex_9e.hex_b5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibSmoothDec
import Theorems.hex_17.hex_9d.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_eventually_good
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_90.hex_7e.Thm_Formalism_FourierDecayAlt_P_PBC_eventually_good
import Theorems.hex_e4.hex_3b.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_unit
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_bf.hex_07.Thm_Formalism_L2_SG_RealObj_FlagExtensionRegularity_dl_eq
import Theorems.hex_bc.hex_1f.Thm_Formalism_MainNotions_Pk_EvD_toL
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_FinWeilO_IsLatRep_unit
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_3d.hex_8f.Thm_PI_PinHostLoc_UnitaryGroupMassFormula_unit
import Theorems.hex_fa.hex_2a.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_dl_eq
import Theorems.hex_75.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_dl_eq
import Theorems.hex_55.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_HermitianLiftIdentities_dl_eq
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_7d.hex_2a.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_dl_eq
import Theorems.hex_ff.hex_f3.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_eisInt_col
import Theorems.hex_f4.hex_9d.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_integral_count_Xi
import Theorems.hex_d7.hex_2b.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_invL_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix SchwartzMap ContDiff Topology
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
theorem _root_.solution (χ : HChar F) (c : HeightOneSpectrum (𝓞 F) → ℕ) (g : GA F 2) {C : ℂ}
    (hC : ∀ h : GA F 2, thetaS (Phi c) h = C * ((absD h)⁻¹ : ℝ) * thetaT (PhiH c) h) (p : Pp F) :
    UpperTheory.V.TR.chart (fun g' => eisInt χ (Phi c) g' p.1 p.2) g =ᶠ[𝓝 (UpperTheory.V.TR.oneL F 2)]
      fun x => (C * Ac g x * Dc g x) * Rc χ c g p (invL x) := by
  filter_upwards [eventually_good g] with x ⟨_, _, hxu, hxd⟩
  set y : GL (Fin 2) (UpperTheory.V.TR.Rinf F) := (show IsUnit (Matrix.of x) from hxu).unit
  have hy : UpperTheory.V.TR.toL y.val = x := rfl
  have hyi : UpperTheory.V.TR.toL (y⁻¹).val = invL x := by rw [← invL_val, hy]
  rw [← hy, UpperTheory.V.TR.chart_val, eisInt_col χ c g hC, dl_eq g y hxd, Ac, Dc, Rc, integral_count_Xi, hyi, hy]
end UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
