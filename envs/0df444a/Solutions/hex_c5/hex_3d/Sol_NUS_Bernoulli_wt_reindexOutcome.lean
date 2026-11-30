-- Prove2me | solution 1 for NUS.Bernoulli.wt_reindexOutcome
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:21:08.206298+00:00
-- url     : https://prove2.me/submissions/6cd0bf21-1b7e-49f1-a57d-c1aa9d58c307

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {a b : Type*} [Fintype a] [Fintype b]
    (e : a ≃ b) (θ : ℝ) (w : b → Bool) :
    wt θ (reindexOutcome e w) = wt θ w := by
  unfold wt reindexOutcome
  exact e.prod_comp (fun t => if w t then θ else 1 - θ)
end NUS.Bernoulli
