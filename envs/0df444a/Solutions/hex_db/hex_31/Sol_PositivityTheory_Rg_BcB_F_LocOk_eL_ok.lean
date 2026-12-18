-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.LocOk.eL_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:51:37.541426+00:00
-- url     : https://prove2.me/submissions/cff88a33-d3ba-4929-a5e5-4527743ba0cb

import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_d3.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLocallyConstant
import Definitions.hex_79.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfBlockDetIntegralGLInvariant
import Definitions.hex_86.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLevelsEqIntegralGLOfUnramified
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_5d.hex_0c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BorelApproximation
import Definitions.hex_ec.hex_89.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ZeroContDiffOnSupported
import Definitions.hex_eb.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PLocOk
import Theorems.hex_41.hex_6c.Thm_PositivityTheory_Rg_BcB_F_LocOk_lev_out
import Theorems.hex_11.hex_aa.Thm_P2M_PositivityTheory_Rg_BcB_F_LocOk_lev__out_dcfc38cb9f7e
import Theorems.hex_72.hex_3d.Thm_PositivityTheory_Rg_BcB_F_LocOk_out3
import Theorems.hex_59.hex_15.Thm_PositivityTheory_Rg_BcB_F_LocOk_wirtinger_sub
import Theorems.hex_c7.hex_f2.Thm_PositivityTheory_Rg_BcB_F_LocOk_idemH
import Theorems.hex_3b.hex_30.Thm_P2M_PositivityTheory_Rg_BcB_F_LocOk_idemH__1faeb192fae2
import Theorems.hex_24.hex_ed.Thm_PositivityTheory_Rg_BcB_F_LocOk_diagH
import Theorems.hex_13.hex_ed.Thm_PositivityTheory_Rg_BcB_F_LocOk_lm_ok
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.LocOk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (d : LocData E n) {a : ℕ}
namespace PositivityTheory.Rg.BcB.F.LocOk
theorem _root_.solution (h1 : IdemAlg) (hd : d.Ok) (ha : a ≤ n) : (d.eL a).Ok d.P :=
  lm_ok d h1 hd ha _ _ (wirtinger_sub d) (fun w _ x y => diagH d _ (fun _ => idemH d h1 hd ha w) x y)
    (fun w _ => idemH d h1 hd ha w) (fun w => idemH₂ d h1 hd ha w)
    (fun w hw => by show idem (d.lev a w) = _; rw [lev_out d (out3 d hw).1 (out3 d hw).2])
    (fun w hw => by show idem (d.lev₂ a w) = _; rw [lev₂_out d (out3 d hw).2])
end PositivityTheory.Rg.BcB.F.LocOk
