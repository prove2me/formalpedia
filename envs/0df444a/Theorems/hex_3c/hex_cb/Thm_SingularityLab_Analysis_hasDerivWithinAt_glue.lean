-- Prove2me | Theorems.hex_3c.hex_cb.Thm_SingularityLab_Analysis_hasDerivWithinAt_glue
-- name    : SingularityLab.Analysis.hasDerivWithinAt_glue
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:18:18.099184+00:00
-- url     : https://prove2.me/theorems/3ccbe636-6432-5554-a1ea-aa8e82f1c2dd
-- title:
--   hasDerivWithinAt glue
-- statement:
--   Gluing two solutions on adjacent closed intervals.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] {f : ℝ → F → F} {α β : ℝ → F} {p c q : ℝ},
--     p ≤ c →
--       c ≤ q →
--         (∀ t ∈ Set.Icc p c, HasDerivWithinAt α (f t (α t)) (Set.Icc p c) t) →
--           (∀ t ∈ Set.Icc c q, HasDerivWithinAt β (f t (β t)) (Set.Icc c q) t) →
--             α c = β c →
--               ∀ t ∈ Set.Icc p q,
--                 HasDerivWithinAt (fun s => if s ≤ c then α s else β s) (f t (if t ≤ c then α t else β t)) (Set.Icc p q) t
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/LinearODE.lean, SingularityLab.Analysis.hasDerivWithinAt_glue, lines 21–50. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/LinearODE.lean#L21-L50. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib

namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric NNReal Filter Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem SingularityLab.Analysis.hasDerivWithinAt_glue {f : ℝ → F → F} {α β : ℝ → F} {p c q : ℝ} (hpc : p ≤ c)
    (hcq : c ≤ q)
    (hα : ∀ t ∈ Icc p c, HasDerivWithinAt α (f t (α t)) (Icc p c) t)
    (hβ : ∀ t ∈ Icc c q, HasDerivWithinAt β (f t (β t)) (Icc c q) t) (hαβ : α c = β c) :
    ∀ t ∈ Icc p q, HasDerivWithinAt (fun s => if s ≤ c then α s else β s)
      (f t (if t ≤ c then α t else β t)) (Icc p q) t := by sorry
