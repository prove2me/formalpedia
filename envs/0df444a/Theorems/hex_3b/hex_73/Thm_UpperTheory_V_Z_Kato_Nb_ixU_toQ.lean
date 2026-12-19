-- Prove2me | Theorems.hex_3b.hex_73.Thm_UpperTheory_V_Z_Kato_Nb_ixU_toQ
-- name    : UpperTheory.V.Z.Kato.Nb.ixU_toQ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:57:47.913317+00:00
-- url     : https://prove2.me/theorems/3b73bb82-069f-5f03-9963-b12b76904b83
-- title:
--   Nb: ix U to Q
-- statement:
--   The Nb construction uses the ix U to Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/NatCastNeOfCop.lean#L161-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/NatCastNeOfCop.lean#L161-L167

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

theorem UpperTheory.V.Z.Kato.Nb.ixU_toQ {M l L N : ℕ} [NeZero M] (hM : M = N * l ^ L) (x : ZMod N) (i : Fin 2) :
    ∃ j : ℤ, ixU l L N x i = toQ M (rz M (aU l L N x)) i + j := by sorry
