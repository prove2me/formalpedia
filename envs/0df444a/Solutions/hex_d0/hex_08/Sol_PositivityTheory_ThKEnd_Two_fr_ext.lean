-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.fr_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:50:58.036483+00:00
-- url     : https://prove2.me/submissions/769ed637-30f6-4168-a2de-36ef44a93824

import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Definitions.hex_e0.hex_de.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StageSub
import Definitions.hex_74.hex_ce.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
import Theorems.hex_5f.hex_0e.Thm_PositivityTheory_ThKEnd_Grp_form_yx
import Theorems.hex_b3.hex_e2.Thm_PositivityTheory_ThKEnd_Grp_fr_inv
import Theorems.hex_80.hex_e9.Thm_PositivityTheory_ThKEnd_Grp_incM_mul
import Theorems.hex_83.hex_9f.Thm_PositivityTheory_ThKEnd_Grp_incM_one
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
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}
variable (h : IsCMExt F E σ) (hJ : ∀ i j, σ (W.J j i) = -W.J i j) (hH : IsPlane σ H W W₁)
include h hJ hH
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution {n : Type} {M N : Matrix n (Fin d) (AE F E)} (h1 : M * incM F H.ι = N * incM F H.ι)
    (h2 : M *ᵥ incV F H.x = N *ᵥ incV F H.x) (h3 : M *ᵥ incV F H.y = N *ᵥ incV F H.y) : M = N := by
  obtain ⟨A, h4, -⟩ := fr_inv (form_yx h (Or.inr hJ) hH) hH
  have e : M * incM F (fr H.ι H.x H.y) = N * incM F (fr H.ι H.x H.y) := by
    ext i (j | j)
    · exact congrFun (congrFun h1 i) j
    · fin_cases j
      exacts [congrFun h2 i, congrFun h3 i]
  rw [← Matrix.mul_one M, ← Matrix.mul_one N, ← incM_one, ← h4, incM_mul, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
end PositivityTheory.ThKEnd.Two
