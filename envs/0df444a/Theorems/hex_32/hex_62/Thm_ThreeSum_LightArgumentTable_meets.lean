-- Prove2me | Theorems.hex_32.hex_62.Thm_ThreeSum_LightArgumentTable_meets
-- name    : ThreeSum.LightArgumentTable.meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:40:28.27728+00:00
-- url     : https://prove2.me/theorems/32624dbf-8503-424b-80a1-f2b916581a8e
-- title:
--   Light Argument Table: meets
-- statement:
--   The Light Argument Table construction uses the meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightArgumentTable.lean#L47-L60
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightArgumentTable.lean#L47-L60

import Definitions.hex_e6.hex_53.Def_Submission_ThreeSum_LightFiniteTable
import Definitions.hex_c6.hex_03.Def_Submission_ThreeSum_LightArgumentTable
import Theorems.hex_1e.hex_4d.Thm_ThreeSum_LightFiniteTable_meets

set_option autoImplicit false
open ThreeSum ThreeSum.LightArgumentTable
open Light
variable {lim : Limits} {P : Program} {depth : ℕ}

theorem ThreeSum.LightArgumentTable.meets {proc N : ℕ} (hp : P[proc]?=some (stores 0 N))
    (xs : List ℤ) (hlen : xs.length=N) (base : ℕ) (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hspace : base+N≤lim.space) :
    Meets lim P proc depth ((base : ℤ)::xs) μ (5*N)
      (fun z ν => z=(base : ℤ) ∧ Seg ν base xs ∧ SameOutside μ ν base N) := by sorry
