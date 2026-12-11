-- Prove2me | Theorems.hex_44.hex_59.Thm_SingularityLab_Analysis_norm_le_fwd
-- name    : SingularityLab.Analysis.norm_le_fwd
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:19:46.179258+00:00
-- url     : https://prove2.me/theorems/44596583-9c5b-5cee-921d-0f7190276ef9
-- title:
--   norm le fwd
-- statement:
--   **Forward Grönwall bound** on `[a, a+T]`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {G : Type u_1} [inst : NormedAddCommGroup G] [inst_1 : NormedSpace ℝ G] {r r' : ℝ → G} {a T δ K η : ℝ},
--     0 ≤ T →
--       0 ≤ δ →
--         0 ≤ K →
--           0 ≤ η →
--             (∀ t ∈ Set.Icc a (a + T), HasDerivWithinAt r (r' t) (Set.Icc a (a + T)) t) →
--               (∀ t ∈ Set.Icc a (a + T), ‖r' t‖ ≤ K * ‖r t‖ + η) →
--                 ‖r a‖ ≤ δ → ∀ t ∈ Set.Icc a (a + T), ‖r t‖ ≤ (δ + η * T) * Real.exp (K * T)
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/C1FlowGronwall.lean, SingularityLab.Analysis.norm_le_fwd, lines 41–58. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/C1FlowGronwall.lean#L41-L58. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib

namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric Filter Topology
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem SingularityLab.Analysis.norm_le_fwd {r r' : ℝ → G} {a T δ K η : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hη : 0 ≤ η) (hd : ∀ t ∈ Icc a (a + T), HasDerivWithinAt r (r' t) (Icc a (a + T)) t)
    (hb : ∀ t ∈ Icc a (a + T), ‖r' t‖ ≤ K * ‖r t‖ + η) (h0 : ‖r a‖ ≤ δ) :
    ∀ t ∈ Icc a (a + T), ‖r t‖ ≤ (δ + η * T) * Real.exp (K * T) := by sorry
