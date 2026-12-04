-- Prove2me | solution 1 for PositivityTheory.ThKF.Cart.incM_piInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:03:58.823322+00:00
-- url     : https://prove2.me/submissions/f2e2580d-a0c2-4ed7-992e-f36c4022bc50

import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_c8.hex_45.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanA
import Theorems.hex_30.hex_80.Thm_PositivityTheory_ThKF_Cart_piInf_tmul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.Cart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {β : Type} [Fintype β] [DecidableEq β]
namespace PositivityTheory.ThKF.Cart
theorem _root_.solution {m : ℕ} {w : InfinitePlace F} (τ : EmbOver E w) (J : Matrix (Fin m) (Fin m) E) :
    (incM F J).map (piInf τ) = J.map τ.1 := by
  ext i j
  show piInf τ ((1 : AF F) ⊗ₜ[F] J i j) = _
  rw [piInf_tmul]
  show InfinitePlace.Completion.extensionEmbedding w 1 * _ = _
  rw [map_one, one_mul]
  rfl
end PositivityTheory.ThKF.Cart
