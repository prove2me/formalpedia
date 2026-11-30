-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.ffb_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:57:29.753801+00:00
-- url     : https://prove2.me/submissions/1f4211e7-071f-4e3a-815a-ac3783afc3a0

import Definitions.hex_3e.hex_09.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_OpLocal
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_85.hex_0d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatProd
import Theorems.hex_b4.hex_cc.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_isDom_omB
import Theorems.hex_8f.hex_e3.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_ffl_opApply
import Theorems.hex_96.hex_6c.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_polyOp_ck


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSectionVars false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
namespace Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
theorem _root_.solution {o κ : ℕ} {Θ : B.DiffOp P.k P.r Wp Wq} (h : PInv P Bs o κ Θ) {J : B.Mat P.k P.r → (Wq →L[ℂ] Wp)}
    (hJ : J ∈ FFB P Bs) : B.opApply Θ J ∈ FFB P Bs :=
  ffl_opApply Bs (UU := B.GPos Bs) (isDom_omB Bs) (fun _ hg hG => ⟨hG, hg.1⟩) (polyOp_ck h.1 _) h.2 hJ
end Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
