-- Prove2me | Theorems.hex_45.hex_3a.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_frame_embedding_projection
-- name    : GlobalTheory.CompanionTheory.PlaneSA.OfTwo.frame_embedding_projection
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:06:50.920976+00:00
-- url     : https://prove2.me/theorems/453add6c-1c87-51ad-9d99-4a47698c09b7
-- title:
--   Of Two: frame embedding projection
-- statement:
--   The Of Two construction uses the frame embedding projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeFrameEmbedding.lean#L134-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeFrameEmbedding.lean#L134-L151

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

theorem GlobalTheory.CompanionTheory.PlaneSA.OfTwo.frame_embedding_projection {V : Matrix m n S} {P : Matrix n m S} (h : P * V = 1) {g : Matrix m m S}
    (h1 : g * (1 - V * P) = 1 - V * P) (h2 : (1 - V * P) * g = 1 - V * P) :
    emb0 V P (P * g * V) = g := by sorry
