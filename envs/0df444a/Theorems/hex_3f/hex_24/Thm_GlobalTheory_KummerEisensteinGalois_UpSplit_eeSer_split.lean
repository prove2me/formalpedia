-- Prove2me | Theorems.hex_3f.hex_24.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_eeSer_split
-- name    : GlobalTheory.KummerEisensteinGalois.UpSplit.eeSer_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:54:51.834428+00:00
-- url     : https://prove2.me/theorems/3f24eb15-05de-5d95-83cf-dcfe3454d5f5
-- title:
--   Up Split: ee Ser split
-- statement:
--   The Up Split construction uses the ee Ser split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L236-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L236-L252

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

theorem GlobalTheory.KummerEisensteinGalois.UpSplit.eeSer_split (N p m : ℕ) [hp : Fact p.Prime] (ψ : DirichletCharacter K (p ^ m)) (t : ℤ) (ζ : K) :
    eeSer N p m ψ t ζ = (fun n => if n = 0 then 0 else eePos N p m ψ t ζ false n) +
      vp p (eeSer N p m ψ t ζ) := by sorry
