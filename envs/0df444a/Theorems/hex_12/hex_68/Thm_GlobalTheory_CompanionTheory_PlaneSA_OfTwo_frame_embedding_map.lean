-- Prove2me | Theorems.hex_12.hex_68.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_frame_embedding_map
-- name    : GlobalTheory.CompanionTheory.PlaneSA.OfTwo.frame_embedding_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:06:41.469129+00:00
-- url     : https://prove2.me/theorems/12689a0c-b233-522b-b0e0-72fd126c15ad
-- title:
--   Of Two: frame embedding map
-- statement:
--   The Of Two construction uses the frame embedding map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeFrameEmbedding.lean#L168-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeFrameEmbedding.lean#L168-L180

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_7f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeFrameEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.OfTwo
variable {S : Type} [CommRing S] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.CompanionTheory.PlaneSA.OfTwo.frame_embedding_map {S' : Type} [CommRing S'] (f : S →+* S') (V : Matrix m n S) (P : Matrix n m S)
    (x : Matrix n n S) : (emb0 V P x).map f = emb0 (V.map f) (P.map f) (x.map f) := by sorry
