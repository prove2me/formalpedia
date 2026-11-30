-- Prove2me | Theorems.hex_3f.hex_29.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_eePos_split
-- name    : GlobalTheory.KummerEisensteinGalois.UpSplit.eePos_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:54:38.662737+00:00
-- url     : https://prove2.me/theorems/3f29fe34-e615-4d99-9508-804f924c576c
-- title:
--   Up Split: ee Pos split
-- statement:
--   The Up Split construction uses the ee Pos split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L158-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L158-L204

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UpSplit
open GlobalTheory.KummerEisensteinGalois
variable {K : Type*} [Field K] [CharZero K]

theorem GlobalTheory.KummerEisensteinGalois.UpSplit.eePos_split (N p m : ℕ) [hp : Fact p.Prime] (ψ : DirichletCharacter K (p ^ m)) (t : ℤ) (ζ : K)
    (n : ℕ) (hn : n ≠ 0) :
    eePos N p m ψ t ζ true n = eePos N p m ψ t ζ false n +
      (if p ∣ n then eePos N p m ψ t ζ true (n / p) else 0) := by sorry
