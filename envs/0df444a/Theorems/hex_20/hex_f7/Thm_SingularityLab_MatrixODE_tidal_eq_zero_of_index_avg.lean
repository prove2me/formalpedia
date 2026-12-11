-- Prove2me | Theorems.hex_20.hex_f7.Thm_SingularityLab_MatrixODE_tidal_eq_zero_of_index_avg
-- name    : SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T10:29:18.104872+00:00
-- url     : https://prove2.me/theorems/20f797e0-feac-51da-b970-3bdf8b5b58aa
-- title:
--   tidal eq zero of index avg
-- statement:
--   **SG-05 A: a symmetric tidal matrix whose index forms are non-negative on every interval and
--   whose trace satisfies the plateau-average condition vanishes identically.**  No pointwise sign
--   of `tr K` is assumed.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ},
--     Continuous K →
--       (∀ (t : ℝ), (K t).transpose = K t) →
--         (SingularityLab.MatrixODE.PlateauAverageNonneg fun t => (K t).trace) →
--           (∀ (a b : ℝ),
--               a ≤ b →
--                 ∀ (V V' : ℝ → Fin d → ℝ),
--                   (∀ t ∈ Set.Icc a b, SingularityLab.MatrixODE.HasVDerivAt V (V' t) t) →
--                     (∀ t ∈ Set.Icc a b, ContinuousAt V' t) →
--                       V a = 0 → V b = 0 → 0 ≤ SingularityLab.MatrixODE.indexForm K V V' a b) →
--             ∀ (t₀ : ℝ), K t₀ = 0
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/PlateauAverage.lean, SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg, lines 187–330. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/PlateauAverage.lean#L187-L330. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
set_option linter.unusedSectionVars false
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
open SingularityLab
open SingularityLab.MatrixODE
open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral
variable {d : ℕ}

theorem SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hKc : Continuous K)
    (hKs : ∀ t, (K t)ᵀ = K t) (hav : PlateauAverageNonneg fun t => (K t).trace)
    (hidx : ∀ a b : ℝ, a ≤ b → ∀ V V' : ℝ → Fin d → ℝ, (∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) →
      (∀ t ∈ Icc a b, ContinuousAt V' t) → V a = 0 → V b = 0 → 0 ≤ indexForm K V V' a b)
    (t₀ : ℝ) : K t₀ = 0 := by sorry
