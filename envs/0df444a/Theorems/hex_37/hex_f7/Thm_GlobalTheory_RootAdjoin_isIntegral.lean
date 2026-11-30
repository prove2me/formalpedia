-- Prove2me | Theorems.hex_37.hex_f7.Thm_GlobalTheory_RootAdjoin_isIntegral
-- name    : GlobalTheory.RootAdjoin.isIntegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:11:46.659652+00:00
-- url     : https://prove2.me/theorems/37f7ba39-e597-5523-b02d-3f14fdf947c4
-- title:
--   Root Adjoin: is Integral
-- statement:
--   The Root Adjoin construction uses the is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularAdjoinRoots.lean#L88-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularAdjoinRoots.lean#L88-L99

import Mathlib
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularAdjoinRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open MvPolynomial
open GlobalTheory GlobalTheory.RootAdjoin
variable {R : Type} [CommRing R] {r : ℕ} (n : ℕ) (x : Fin r → R)

theorem GlobalTheory.RootAdjoin.isIntegral (hn : 0 < n) : Algebra.IsIntegral R (MvPolynomial (Fin r) R ⧸ rel n x) := by sorry
