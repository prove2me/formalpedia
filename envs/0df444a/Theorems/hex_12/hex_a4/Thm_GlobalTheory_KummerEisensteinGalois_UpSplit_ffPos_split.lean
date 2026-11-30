-- Prove2me | Theorems.hex_12.hex_a4.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_ffPos_split
-- name    : GlobalTheory.KummerEisensteinGalois.UpSplit.ffPos_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:40.571906+00:00
-- url     : https://prove2.me/theorems/12a4d565-31c3-50a6-854d-8a02806e9604
-- title:
--   Up Split: ff Pos split
-- statement:
--   The Up Split construction uses the ff Pos split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L86-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L86-L132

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

theorem GlobalTheory.KummerEisensteinGalois.UpSplit.ffPos_split (N p m k : ℕ) [hp : Fact p.Prime] (ψ : DirichletCharacter K (p ^ m)) (x t : ℤ) (ζ : K)
    (n : ℕ) (hn : n ≠ 0) :
    ffPos N p m k ψ x t ζ true n = ffPos N p m k ψ x t ζ false n +
      (if p ∣ n then ffPos N p m k ψ ((p : ℤ) * x) t ζ true (n / p) else 0) := by sorry
