-- Prove2me | Theorems.hex_1e.hex_27.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_exists_preimage
-- name    : GlobalTheory.CompanionTheory.PlaneSA.OfTwo.exists_preimage
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:46:15.03413+00:00
-- url     : https://prove2.me/theorems/1e27cf2f-ee64-5d57-af85-5f0a747f2996
-- title:
--   Of Two: exists preimage
-- statement:
--   The Of Two construction uses the exists preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfConjEq.lean#L23-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfConjEq.lean#L23-L58

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_7f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeFrameEmbedding
import Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfConjEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Formalism.UG Sa2 Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.OfTwo
variable {S : Type} [CommRing S] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {c : S →+* S} {J : Matrix m m S} {K : Matrix n n S} {a : S} {V : Matrix m n S} {P : Matrix n m S}

theorem GlobalTheory.CompanionTheory.PlaneSA.OfTwo.exists_preimage (h : IsFrame c J K a V P) {b : S} (hab : b * a = 1) {L : Matrix m m S}
    (hL : L * J = 1) (g : UJ c J) (hq : (g.1 : Matrix m m S) * (1 - V * P) = 1 - V * P) :
    ∃ y : UJ c K, uHom h y = g ∧ (y.1 : Matrix n n S) = P * (g.1 : Matrix m m S) * V := by sorry
