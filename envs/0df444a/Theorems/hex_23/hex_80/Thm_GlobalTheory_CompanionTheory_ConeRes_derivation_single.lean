-- Prove2me | Theorems.hex_23.hex_80.Thm_GlobalTheory_CompanionTheory_ConeRes_derivation_single
-- name    : GlobalTheory.CompanionTheory.ConeRes.derivation_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:16:24.312106+00:00
-- url     : https://prove2.me/theorems/2380edbf-25bf-4e15-a1f7-17aa49d882de
-- title:
--   Cone Res: derivation single
-- statement:
--   The Cone Res construction uses the derivation single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaurentPartialDerivationUnique.lean#L35-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaurentPartialDerivationUnique.lean#L35-L57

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

theorem GlobalTheory.CompanionTheory.ConeRes.derivation_single (k : Fin d)
    (D : Derivation K (AddMonoidAlgebra K (Fin d →₀ ℤ)) (AddMonoidAlgebra K (Fin d →₀ ℤ)))
    (hD : ∀ j : Fin d, D (single (Finsupp.single j 1) 1) = if j = k then 1 else 0)
    (m : Fin d →₀ ℤ) :
    D (single m 1) = (m k) • single (m - Finsupp.single k 1) (1 : K) := by sorry
