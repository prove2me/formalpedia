-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.norm_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T18:37:44.174505+00:00
-- url     : https://prove2.me/submissions/6a63be89-23b6-4a94-a35b-1cd7537251af

import Definitions.hex_c5.hex_ae.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SExpDefs
import Definitions.hex_8b.hex_16.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_MixedFourierArchSchwartz
import Definitions.hex_a2.hex_62.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_UnitaryTransvectionZeroSecondMemClosure
import Definitions.hex_e1.hex_f6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PointwiseThetaExpansion
import Definitions.hex_d7.hex_22.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LocalExpansionHolds
import Definitions.hex_f8.hex_f2.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_AbsoluteConvergenceHolds
import Definitions.hex_e2.hex_fe.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_MeasurePreservingPhiA
import Definitions.hex_e9.hex_5b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IdeleModuleFiniteEmbeddingUnit
import Definitions.hex_14.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_FourierExpansionHolds
import Theorems.hex_71.hex_08.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_norm_omega
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_c5.hex_01.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_norm_mul
import Theorems.hex_4e.hex_f8.Thm_GlobalTheory_CMVal_Euler_norm_omega
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin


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
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published Filter Topology
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
theorem _root_.solution {ω : HChar F} (hfin : IsOfFinOrder ω) (t : {r : ℝ // 0 < r}) (u : normOneSubgroup F) :
    ‖wt ω t u‖ = (t : ℝ) := by
  rw [wt, norm_mul, norm_inv, norm_omega hfin, inv_one, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos t.2]
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
