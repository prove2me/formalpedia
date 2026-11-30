-- Prove2me | solution 1 for Phillips.summable_norm_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:26.84065+00:00
-- url     : https://prove2.me/submissions/b2d2c978-ec5a-4172-bcd8-decde5b6c0b0

module
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Theorems.hex_36.hex_64.Thm_Phillips_sum_norm_eval_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 800000
open Phillips
open Filter
open scoped BigOperators Topology
variable {𝕜 : Type*} [RCLike 𝕜]
namespace Phillips
theorem _root_.solution (φ : Linfty 𝕜 →L[𝕜] 𝕜) :
    Summable (fun k : ℕ => ‖φ (e k)‖) :=
  summable_of_sum_le (fun _ => norm_nonneg _) (sum_norm_eval_le φ)
end Phillips
