-- Prove2me | solution 1 for PositivityTheory.ThKG.Tow.Stab.piInf_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:17:55.490725+00:00
-- url     : https://prove2.me/submissions/913f99c8-953c-4f51-9c15-cf39838a91e2

import Definitions.hex_c4.hex_06.Def_Development_WeilBound_ThetaLifts_TowerModels_ExistsHaarOfIsCompact
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_63.hex_ea.Def_Development_WeilBound_ThetaLifts_TowerModels_StabCpt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.ThKG.Tow.Stab
open scoped TensorProduct Matrix Pointwise RestrictedProduct
open NumberField IsDedekindDomain Topology Filter GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
attribute [local instance] ae_ring ae_t2 ae_smul
omit [NumberField E]
namespace PositivityTheory.ThKG.Tow.Stab
theorem _root_.solution {w : InfinitePlace F} (τ : EmbOver E w) (a : AF F) (z : AE F E) :
    piInf τ (a • z) = InfinitePlace.Completion.extensionEmbedding w (a.1 w) * piInf τ z := by
  have : piInf τ (algebraMap (AF F) (AE F E) a) = InfinitePlace.Completion.extensionEmbedding w (a.1 w) := by
    change InfinitePlace.Completion.extensionEmbedding w (a.1 w) * τ.1 1 = _
    rw [map_one, mul_one]
  rw [Algebra.smul_def, map_mul, this]
end PositivityTheory.ThKG.Tow.Stab
