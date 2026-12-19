-- Prove2me | Theorems.hex_0b.hex_3e.Thm_UpperTheory_V_Z_Kato_Nb_aVT_mod
-- name    : UpperTheory.V.Z.Kato.Nb.aVT_mod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T18:03:29.866491+00:00
-- url     : https://prove2.me/theorems/0b3e26d1-6eea-5e09-b06c-68d736e7b1f2
-- title:
--   Nb: a VT mod
-- statement:
--   The Nb construction uses the a VT mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/NatCastNeOfCop.lean#L122-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/NatCastNeOfCop.lean#L122-L133

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_9c.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_NatCastNeOfCop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix Classical
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.Kd.K4
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Nb

theorem UpperTheory.V.Z.Kato.Nb.aVT_mod {l L N p : ℕ} (hL : 1 ≤ L) (hl : l ≠ 0) (hN : N ≠ 0) (hp : Nat.Coprime p (l * N)) :
    ((aVT l L N p 0 : ℤ) : ZMod l) = 0 ∧ ((aVT l L N p 1 : ℤ) : ZMod l) = N := by sorry
