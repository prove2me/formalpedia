-- Prove2me | Theorems.hex_23.hex_36.Thm_SingularityLab_MatrixODE_PlateauAverageNonneg_comp_affine
-- name    : SingularityLab.MatrixODE.PlateauAverageNonneg.comp_affine
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:21:42.167415+00:00
-- url     : https://prove2.me/theorems/23367651-c9d7-518e-954e-64bfacec1327
-- title:
--   comp affine
-- statement:
--   The averaged condition survives an affine change of parameter (one direction).
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {r : ℝ → ℝ},
--     SingularityLab.MatrixODE.PlateauAverageNonneg r →
--       ∀ {a : ℝ}, a ≠ 0 → ∀ (b : ℝ), SingularityLab.MatrixODE.PlateauAverageNonneg fun s => a ^ 2 * r (a * s + b)
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/PlateauAverage.lean, SingularityLab.MatrixODE.PlateauAverageNonneg.comp_affine, lines 101–114. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/PlateauAverage.lean#L101-L114. GitHub mirror push has not been confirmed and is tracked separately.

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

theorem SingularityLab.MatrixODE.PlateauAverageNonneg.comp_affine {r : ℝ → ℝ} (hr : PlateauAverageNonneg r) {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) : PlateauAverageNonneg fun s => a ^ 2 * r (a * s + b) := by sorry
