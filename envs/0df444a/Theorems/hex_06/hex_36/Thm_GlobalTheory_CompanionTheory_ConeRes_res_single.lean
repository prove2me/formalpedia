-- Prove2me | Theorems.hex_06.hex_36.Thm_GlobalTheory_CompanionTheory_ConeRes_res_single
-- name    : GlobalTheory.CompanionTheory.ConeRes.res_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:14:35.8068+00:00
-- url     : https://prove2.me/theorems/06361199-efad-57c0-b196-da212b79dd87
-- title:
--   Cone Res: res single
-- statement:
--   The Cone Res construction uses the res single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaurentPartialDerivationUnique.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaurentPartialDerivationUnique.lean#L64-L66

import Mathlib
import Definitions.hex_6e.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaurentPartialDerivationUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeRes
open AddMonoidAlgebra
variable {K : Type} [Field K] {d : ℕ}

theorem GlobalTheory.CompanionTheory.ConeRes.res_single (m : Fin d →₀ ℤ) (c : K) :
    res K d (single m c) = if m = -(∑ j : Fin d, Finsupp.single j 1) then c else 0 := by sorry
