-- Prove2me | Theorems.hex_03.hex_88.Thm_GlobalTheory_PDivGroup_pow_char_eq_zero_of_verschiebung
-- name    : GlobalTheory.PDivGroup.pow_char_eq_zero_of_verschiebung
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:10:52.17899+00:00
-- url     : https://prove2.me/theorems/0388e447-8850-5d63-afb1-0a8d4743af84
-- title:
--   PDiv Group: pow char eq zero of verschiebung
-- statement:
--   The PDiv Group construction uses the pow char eq zero of verschiebung property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowCharEqZeroOfKillsVerschiebung.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowCharEqZeroOfKillsVerschiebung.lean#L18-L29

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_57.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowCharEqZeroOfKillsVerschiebung
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.pow_char_eq_zero_of_verschiebung (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (h : (p : R) = 0) (G : PDivGroup p R) (n : ℕ) (χ : CartierDual R ((frobTwist h G).A n))
    (hχ : ∀ a : G.A n, χ ((verschiebung h G).app n a) = 0) : χ ^ p = 0 := by sorry
