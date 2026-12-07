-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.StepZero.up_deco_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:13.498174+00:00
-- url     : https://prove2.me/submissions/cffa4ad7-1eac-4b6d-997c-d4626b8be561

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_d1.hex_23.Thm_GlobalTheory_LvT_StartTie_ForgetsFrames_up
import Theorems.hex_99.hex_f4.Thm_GlobalTheory_LvT_StartTie_mv_deco


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.StepZero
open GlobalTheory.LvT.StartTie
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} {y : Ys X n}
namespace GlobalTheory.Mem.Col2.TC.StepZero
theorem _root_.solution (p : PtY ST SG Q y) (P : ST) (q : 𝓞 X.E) (x : Sp X.E n)
    (hN : (p.1.1.deco.1.up P q x).Ok → (p.mv (p.1.1.deco.up P q x)).1.1.deco.1.N = (p.1.1.deco.1.up P q x).N) :
    (p.mv (p.1.1.deco.up P q x)).1.1.deco = p.1.1.deco.up P q x := by
  by_cases hc : (p.1.1.deco.1.up P q x).Ok
  · apply mv_deco
    refine (hN hc).trans ?_
    unfold DecoSet.up
    rw [dif_pos hc]
  · have h1 : p.1.1.deco.up P q x = p.1.1.deco := dif_neg hc
    rw [h1]
    exact congrArg (fun q : PtY ST SG Q y => q.1.1.deco) (dif_pos ⟨p.1.1.2, p.2⟩ : p.mv p.1.1.deco = _)
end GlobalTheory.Mem.Col2.TC.StepZero
