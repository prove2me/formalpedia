-- Prove2me | Theorems.hex_2d.hex_04.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_unitary_of_frame_embedding
-- name    : GlobalTheory.CompanionTheory.PlaneSA.OfTwo.unitary_of_frame_embedding
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:21:36.449137+00:00
-- url     : https://prove2.me/theorems/2d046fef-5ffc-488a-b2ab-4875ef948844
-- title:
--   Of Two: unitary of frame embedding
-- statement:
--   The Of Two construction uses the unitary of frame embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeFrameEmbedding.lean#L99-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeFrameEmbedding.lean#L99-L114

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

theorem GlobalTheory.CompanionTheory.PlaneSA.OfTwo.unitary_of_frame_embedding {c : S →+* S} {J : Matrix m m S} {K : Matrix n n S} {a b : S} {V : Matrix m n S}
    {P : Matrix n m S} (h : IsFrame c J K a V P) (hab : b * a = 1) {x : Matrix n n S}
    (hx : cT c (emb0 V P x) * J * emb0 V P x = J) : cT c x * K * x = K := by sorry
