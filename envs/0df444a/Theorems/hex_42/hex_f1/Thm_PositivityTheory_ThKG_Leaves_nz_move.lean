-- Prove2me | Theorems.hex_42.hex_f1.Thm_PositivityTheory_ThKG_Leaves_nz_move
-- name    : PositivityTheory.ThKG.Leaves.nz_move
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:13:39.317374+00:00
-- url     : https://prove2.me/theorems/42f19081-820e-5424-ac47-bbf74acc708b
-- title:
--   Leaves: nz move
-- statement:
--   The Leaves construction uses the nz move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/CtSmallCone.lean#L59-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/CtSmallCone.lean#L59-L84

import Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
import Definitions.hex_89.hex_d1.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_CtSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Leaves
variable (L : Leaves)
include L
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem PositivityTheory.ThKG.Leaves.nz_move (t : IsTriple B G X om om') {V V' W} (t₂ : IsTriple B (reG G V V' W) X om om')
    (h : ∃ Φ ∈ PolData B (reG G V V' W).M, G.M.I om Φ ≠ 0) : ∃ Φ ∈ PolData B G.M, G.M.I om Φ ≠ 0 := by sorry
