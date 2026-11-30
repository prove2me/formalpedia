-- Prove2me | Theorems.hex_2e.hex_5b.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_fix_left
-- name    : GlobalTheory.CompanionTheory.PlaneSA.OfTwo.fix_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:07:05.826598+00:00
-- url     : https://prove2.me/theorems/2e5bbd8d-24dc-5489-a30f-2789a0482769
-- title:
--   Of Two: fix left
-- statement:
--   The Of Two construction uses the fix left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeFrameEmbedding.lean#L116-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeFrameEmbedding.lean#L116-L132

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

theorem GlobalTheory.CompanionTheory.PlaneSA.OfTwo.fix_left {c : S →+* S} {J : Matrix m m S} {K : Matrix n n S} {a : S} {V : Matrix m n S}
    {P : Matrix n m S} (h : IsFrame c J K a V P) {L : Matrix m m S} (hL : L * J = 1) {g : Matrix m m S}
    (hg : cT c g * J * g = J) (hq : g * (1 - V * P) = 1 - V * P) : (1 - V * P) * g = 1 - V * P := by sorry
