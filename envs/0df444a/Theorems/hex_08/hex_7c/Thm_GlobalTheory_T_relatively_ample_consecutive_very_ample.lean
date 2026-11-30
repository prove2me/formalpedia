-- Prove2me | Theorems.hex_08.hex_7c.Thm_GlobalTheory_T_relatively_ample_consecutive_very_ample
-- name    : GlobalTheory.T.relatively_ample_consecutive_very_ample
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:49:05.09175+00:00
-- url     : https://prove2.me/theorems/087cc7ab-3590-503b-b03d-260f73243518
-- title:
--   T: relatively ample consecutive very ample
-- statement:
--   The T construction uses the relatively ample consecutive very ample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativelyAmpleConsecutiveVeryAmpleStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativelyAmpleConsecutiveVeryAmpleStatement.lean#L8-L9

import Mathlib
import Definitions.hex_4e.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativelyAmpleConsecutiveVeryAmple
import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_17.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativelyAmpleConsecutiveVeryAmpleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relatively_ample_consecutive_very_ample : ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (X : Over (Spec (CommRingCat.of A))) (L : LB X.left), L.IsLB → RelAmple X L → ∃ d : ℕ, 1 ≤ d ∧ ∃ (m : ℕ) (s : Fin (m + 1) → LB.Sec (pw L (d : ℤ))) (m' : ℕ) (s' : Fin (m' + 1) → LB.Sec (pw L ((d + 1 : ℕ) : ℤ))), VeryAmpleBy X.hom (pw L (d : ℤ)) s ∧ VeryAmpleBy X.hom (pw L ((d + 1 : ℕ) : ℤ)) s' := by sorry
