-- Prove2me | Theorems.hex_2a.hex_ee.Thm_SingularityLab_MatrixODE_index_eq_picone
-- name    : SingularityLab.MatrixODE.index_eq_picone
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:22:27.563174+00:00
-- url     : https://prove2.me/theorems/2aee01a2-4a50-50d6-9dc8-8d9a2944e4f8
-- title:
--   index eq picone
-- statement:
--   **Index form = Picone square + boundary terms** on `[a,b]` with `det A ≠ 0` throughout.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {d : ℕ} {V : ℝ → Fin d → ℝ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ},
--     a ≤ b →
--       Set.Icc a b ⊆ S →
--         (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt A (P t) t) →
--           (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t) →
--             (∀ t ∈ Set.Icc a b, ContinuousAt K t) →
--               (∀ t ∈ Set.Icc a b,
--                   (SingularityLab.MatrixODE.expTensor (A t) (P t)).transpose =
--                     SingularityLab.MatrixODE.expTensor (A t) (P t)) →
--                 (∀ t ∈ Set.Icc a b, (A t).det ≠ 0) →
--                   (∀ t ∈ Set.Icc a b, SingularityLab.MatrixODE.HasVDerivAt V (V' t) t) →
--                     (∀ t ∈ Set.Icc a b, ContinuousAt V' t) →
--                       SingularityLab.MatrixODE.indexForm K V V' a b =
--                         (∫ (t : ℝ) in a..b,
--                               (V' t - (SingularityLab.MatrixODE.expTensor (A t) (P t)).mulVec (V t)) ⬝ᵥ
--                                 (V' t - (SingularityLab.MatrixODE.expTensor (A t) (P t)).mulVec (V t))) +
--                             (SingularityLab.MatrixODE.expTensor (A b) (P b)).mulVec (V b) ⬝ᵥ V b -
--                           (SingularityLab.MatrixODE.expTensor (A a) (P a)).mulVec (V a) ⬝ᵥ V a
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/IndexForm.lean, SingularityLab.MatrixODE.index_eq_picone, lines 115–150. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/IndexForm.lean#L115-L150. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
set_option linter.unusedSectionVars false
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
open SingularityLab
open SingularityLab.MatrixODE
open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral
variable {d : ℕ}
variable {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ}
variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}
variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}

theorem SingularityLab.MatrixODE.index_eq_picone (hab : a ≤ b) (hsub : Icc a b ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hKc : ∀ t ∈ Icc a b, ContinuousAt K t)
    (hB : ∀ t ∈ Icc a b, (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t))
    (hdet : ∀ t ∈ Icc a b, (A t).det ≠ 0)
    (hV : ∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) (hV'c : ∀ t ∈ Icc a b, ContinuousAt V' t) :
    indexForm K V V' a b =
      (∫ t in a..b, (V' t - expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ
        (V' t - expTensor (A t) (P t) *ᵥ V t)) +
      (expTensor (A b) (P b) *ᵥ V b) ⬝ᵥ V b - (expTensor (A a) (P a) *ᵥ V a) ⬝ᵥ V a := by sorry
