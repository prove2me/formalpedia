-- Prove2me | Theorems.hex_05.hex_54.Thm_GlobalTheory_T_exists_specialisation_to_strictlyHenselian
-- name    : GlobalTheory.T.exists_specialisation_to_strictlyHenselian
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:47.412671+00:00
-- url     : https://prove2.me/theorems/0554104c-c193-5fc9-b179-07ccf81e601c
-- title:
--   T: exists specialisation to strictly Henselian
-- statement:
--   The T construction uses the exists specialisation to strictly Henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpecialisationToStrictlyHenselianStatement.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpecialisationToStrictlyHenselianStatement.lean#L7-L13

import Mathlib
import Definitions.hex_04.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecialisationToStrictlyHenselian
import Mathlib
import Definitions.hex_88.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivialIff
import Definitions.hex_ab.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecialisationToStrictlyHenselianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_specialisation_to_strictlyHenselian : ∀ (R S O : Type) [CommRing R] [CommRing S] [IsLocalRing S] [CommRing O]
    [HenselianLocalRing O] [IsSepClosed (IsLocalRing.ResidueField O)] [Algebra R S] [Algebra R O]
    (Q y : Ideal R) [Q.IsPrime] [y.IsPrime], Q ≤ y →
    (IsLocalRing.maximalIdeal S).comap (algebraMap R S) = y →
    (IsLocalRing.maximalIdeal O).comap (algebraMap R O) = Q →
    Module.Flat R S → GlobalTheory.LocAcyc.LocPiecesEtale R S → Nonempty (S →ₐ[R] O) := by sorry
