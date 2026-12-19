-- Prove2me | Theorems.hex_38.hex_f1.Thm_CVQKD_Parallel_Reconciliation_randomizedSelectionKernel_total_weight
-- name    : CVQKD.Parallel.Reconciliation.randomizedSelectionKernel_total_weight
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:24.588744+00:00
-- url     : https://prove2.me/theorems/38f1429c-e7a5-5a11-b570-ea2709151235
-- title:
--   randomized Selection Kernel total weight (Parallel.Reconciliation.PrehashSeeded)
-- statement:
--   In the `CVQKD.Parallel.Reconciliation.PrehashSeeded` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Parallel.Reconciliation.randomizedSelectionKernel_total_weight`) establishes the following result: Exact total transition weight before tracing Eve or integrating records.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.randomizedSelectionKernel_total_weight` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Parallel.Reconciliation.randomizedSelectionKernel_total_weight (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) (out : F → X → J) (hout : ∀ f, Measurable (out f)) (A : F → Set X) (hA : ∀ f, MeasurableSet (A f)) (x : X) : (∑ j, (randomizedSelectionKernel p hp hp1 out hout A hA).weight j x) = ∑ f, if x ∈ A f then p f else 0`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/PrehashSeeded.lean#L64-L75

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded

noncomputable section
/-! A concrete finite classical transition: first sample an independent seed,
then apply a fixed measurable deterministic output and acceptance rule. The
resulting family retains the seed in its public index. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
variable {X J F : Type*} [MeasurableSpace X] [Fintype J] [Fintype F]
  [MeasurableSpace J] [MeasurableSingletonClass J]

theorem CVQKD.Parallel.Reconciliation.randomizedSelectionKernel_total_weight
    (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1)
    (out : F → X → J) (hout : ∀ f, Measurable (out f))
    (A : F → Set X) (hA : ∀ f, MeasurableSet (A f)) (x : X) :
    (∑ j, (randomizedSelectionKernel p hp hp1 out hout A hA).weight j x) =
      ∑ f, if x ∈ A f then p f else 0 := by sorry
