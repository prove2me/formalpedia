-- Prove2me | Theorems.hex_22.hex_3b.Thm_P2M_PositivityTheory_ThKG_CayleyTransformDarboux_map_mulVec__16e13761b267
-- name    : P2M_PositivityTheory_ThKG_CayleyTransformDarboux_map_mulVec__16e13761b267
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:58:34.056312+00:00
-- url     : https://prove2.me/theorems/223b7d94-7ab8-50dc-bb7a-aa0ceb6bf726
-- title:
--   P2 M Positivity Theory Th KG Cayley Transform Darboux map mul Vec  16e13761b267: P2 M Positivity Theory Th KG Cayley Transform Darboux map mul Vec  16e13761b267
-- statement:
--   The P2 M Positivity Theory Th KG Cayley Transform Darboux map mul Vec  16e13761b267 construction uses the P2 M Positivity Theory Th KG Cayley Transform Darboux map mul Vec  16e13761b267 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ArchimedeanMultiplicityOneOf.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ArchimedeanMultiplicityOneOf.lean#L23-L24

import Definitions.hex_80.hex_2c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_EmbeddingTransposeVectorZero
import Definitions.hex_54.hex_31.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ExistsTorus
import Definitions.hex_57.hex_60.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedDeterminedBySpherical
import Definitions.hex_1e.hex_f7.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ArchimedeanMultiplicityOneOf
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
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.RealLift PositivityTheory.ThKG.Loc
open FockH1Action (Mat Ix cPair)
open Formalism.BasicNotions.TH (upq Jm)
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {R S R₁ S₁ d d₁ : ℕ}

theorem P2M_PositivityTheory_ThKG_CayleyTransformDarboux_map_mulVec__16e13761b267 {w : InfinitePlace F} (τ : EmbOver E w) {n k : ℕ} (M : Matrix (Fin n) (Fin k) (AE F E)) (v : Fin k → AE F E) :
    piInf τ ∘ (M *ᵥ v) = M.map (piInf τ) *ᵥ (piInf τ ∘ v) := by sorry

alias «PositivityTheory».«ThKG».«CayleyTransformDarboux».«map_mulVec'» := P2M_PositivityTheory_ThKG_CayleyTransformDarboux_map_mulVec__16e13761b267
