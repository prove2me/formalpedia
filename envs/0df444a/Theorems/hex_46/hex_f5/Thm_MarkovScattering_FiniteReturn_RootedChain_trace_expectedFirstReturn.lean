-- Prove2me | Theorems.hex_46.hex_f5.Thm_MarkovScattering_FiniteReturn_RootedChain_trace_expectedFirstReturn
-- name    : MarkovScattering.FiniteReturn.RootedChain.trace_expectedFirstReturn
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:18:29.674117+00:00
-- url     : https://prove2.me/theorems/46f50087-c0ce-5aa1-9ab5-310f3f85a23c
-- title:
--   Mean first return in the finite trace chain
-- statement:
--   Let $M$ be a finite stochastic chain with positive stationary mass $\mu$ and a root $r$ reachable from every state along positive transitions. For a visible set $B$ containing $r$, count steps in the chain obtained by taking successive positive-time hits of $B$. The mean first return to $r$ in trace steps is $\bigl(\sum_{x\in B}\mu(x)\bigr)/\mu(r)$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/FirstReturn.lean#L124-L127

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_c3.hex_02.Def_MarkovScatteringPlanar_FiniteReturn
import Definitions.hex_14.hex_ac.Def_MarkovScatteringPlanar_FirstReturn
import Definitions.hex_eb.hex_08.Def_MarkovScatteringPlanar_TraceKernel

set_option autoImplicit false

open MarkovScattering
open MarkovScattering.FiniteReturn
open Filter Topology
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
open MarkovScattering.FiniteReturn.RootedChain
variable (M : RootedChain Ω)

theorem MarkovScattering.FiniteReturn.RootedChain.trace_expectedFirstReturn (B : Finset Ω) (hr : M.root ∈ B) :
    expectedFirstReturn (M.traceKernel B) ⟨M.root, hr⟩ = (∑ x ∈ B, M.mass x) / M.mass M.root := by sorry
