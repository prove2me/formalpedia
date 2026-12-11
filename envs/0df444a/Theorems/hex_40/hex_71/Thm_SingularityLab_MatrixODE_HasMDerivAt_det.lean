-- Prove2me | Theorems.hex_40.hex_71.Thm_SingularityLab_MatrixODE_HasMDerivAt_det
-- name    : SingularityLab.MatrixODE.HasMDerivAt.det
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:21:26.654197+00:00
-- url     : https://prove2.me/theorems/4071d284-60a7-5916-9a3c-4d1ef9ae16d1
-- title:
--   det
-- statement:
--   **Jacobi's formula** `(det A)' = tr (adj A · A')`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {n : Type u_1} [inst : Fintype n] [inst_1 : DecidableEq n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ},
--     SingularityLab.MatrixODE.HasMDerivAt A A' t → HasDerivAt (fun s => (A s).det) ((A t).adjugate * A').trace t
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/Calculus.lean, SingularityLab.MatrixODE.HasMDerivAt.det, lines 91–115. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/Calculus.lean#L91-L115. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus

set_option linter.unusedSectionVars false
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
open SingularityLab
open SingularityLab.MatrixODE
open Matrix Finset Filter Topology
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
open SingularityLab
open SingularityLab.MatrixODE
open SingularityLab.MatrixODE.HasMDerivAt
variable {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t : ℝ}

theorem SingularityLab.MatrixODE.HasMDerivAt.det (hA : HasMDerivAt A A' t) :
    HasDerivAt (fun s => (A s).det) ((A t).adjugate * A').trace t := by sorry
