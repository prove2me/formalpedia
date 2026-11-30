-- Prove2me | Theorems.hex_16.hex_ad.Thm_GlobalTheory_HenselSU_mul_entries_right
-- name    : GlobalTheory.HenselSU.mul_entries_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:00:23.706687+00:00
-- url     : https://prove2.me/theorems/16ad3200-0189-5d63-b441-7eec02eef96f
-- title:
--   Hensel SU: mul entries right
-- statement:
--   The Hensel SU construction uses the mul entries right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselLiftSpecialUnitaryMatrix.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselLiftSpecialUnitaryMatrix.lean#L12-L14

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselLiftSpecialUnitaryMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.HenselSU
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.HenselSU.mul_entries_right {J : Ideal R} (A B : Matrix n n R)
    (hB : ∀ a b, B a b ∈ J) : ∀ a b, (A * B) a b ∈ J := by sorry
