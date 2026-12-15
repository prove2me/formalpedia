-- Prove2me | solution 1 for Noncomputability.Advances.quantum_nat_unit
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:19:15.360102+00:00
-- url     : https://prove2.me/submissions/fc7e2b1d-2468-4c71-95fd-fbe53d13583c

import Definitions.hex_89.hex_ac.Def_NCCode05
import Definitions.hex_b4.hex_45.Def_NCSharing04
import Definitions.hex_07.hex_5b.Def_NCCriterion
import Definitions.hex_ab.hex_3d.Def_NCOperators
import Definitions.hex_e2.hex_6b.Def_NCModel

/- Advances.Net.Quantum -/
section
/-! Finite evaluation of the one-use quantum optimum in nats.

The trace-polynomial truncation contributes at most one half nat and the
grid introduces at most another half nat. The search is uniform over the two
dimensions and the real rational Choi entries in the manuscript's input. -/

noncomputable section

namespace Noncomputability.Advances
namespace Net

open CapacityPositivity Nonadditivity Entropy Channels Channel
open RationalMatrix (Table matrix)
open scoped Matrix

variable {s : MatrixCode} {T : Channel} (he : Encodes s T)

include he in
theorem objective_eq {t : Table} {ρ : DensityMatrix (Fin T.input)}
    (hρ : ρ.matrix = matrix T.input t) :
    (objective s t).val = price T ρ (trunc T.input T.output) := by
  have hj : matrix (T.output * T.input) (Evaluate.joint s t) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (choiProduct T ρ.matrix) := by
    ext a b : 1
    obtain ⟨⟨x,i⟩, rfl⟩ := (@finProdFinEquiv T.output T.input).surjective a
    obtain ⟨⟨y,j⟩, rfl⟩ := (@finProdFinEquiv T.output T.input).surjective b
    rw [Evaluate.matrix_joint he]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      choiProduct, Matrix.of_apply, hρ]
  have hm (d : ℕ) (u : Table) (r : ℕ) : (RationalMatrix.entropySum (d,u) r).val =
      entropySum (matrix d u) r := RationalMatrix.val_entropySum d u r
  rw [objective, Fraction.val_plus, Fraction.val_flip, ← sub_eq_add_neg,
    he.dims.1, he.dims.2, hm, hm, Evaluate.matrix_receiver he, ← hρ, hj,
    entropySum_reindex, price, KrausChannel.output_matrix]

include he in
theorem score_eq {t : Table} {ρ : DensityMatrix (Fin T.input)}
    (hp : 0 < (matrix T.input t * (matrix T.input t)ᴴ).trace.re)
    (hρ : ρ.matrix = ((((matrix T.input t * (matrix T.input t)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) •
      (matrix T.input t * (matrix T.input t)ᴴ)) :
    (score s t).val = price T ρ (trunc T.input T.output) := by
  rw [score, he.dims.1, if_pos (by rw [val_blank, Evaluate.val_mass]; exact hp)]
  exact objective_eq he (hρ.trans (Evaluate.matrix_normalize _ _).symm)

include he in
theorem score_le (t : Table) : (score s t).val ≤ quantumInfo T.kraus + 1 := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero T.output := ⟨T.output_pos.ne'⟩
  by_cases h : 0 < (matrix T.input t * (matrix T.input t)ᴴ).trace.re
  · let σ := gramState (matrix T.input t) h
    rw [score_eq (ρ := σ) he h rfl]
    have hh := (abs_le.mp (price_error T σ)).1
    linarith [coherent_le_quantumInfo T.kraus σ]
  · rw [score, he.dims.1, if_neg (by rw [val_blank, Evaluate.val_mass]; exact h), val_blank]
    exact add_nonneg (quantumInfo_nonneg T.kraus) zero_le_one

include he in
theorem coherent_le_solve (ρ : DensityMatrix (Fin T.input)) :
    coherent T.kraus ρ ≤ (solve s).val + 1 := by
  obtain ⟨t,ht,σ,hp,hσ,h⟩ := cover_density (mass_le_index T.input T.output) ρ
  have hb : (score s t).val ≤ (solve s).val := by
    apply le_best
    simpa only [he.dims.1, he.dims.2] using ht
  rw [score_eq he hp hσ] at hb
  have hd := (control_price T (mesh_pos _).le h _).trans (half_error T.input T.output)
  linarith only [hb, (abs_le.mp hd).2, (abs_le.mp (price_error T ρ)).2]

include he in
theorem accuracy : |(solve s).val - T.q 0 * Real.log 2| ≤ 1 := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero T.output := ⟨T.output_pos.ne'⟩
  have hq : T.q 0 * Real.log 2 = quantumInfo T.kraus := by
    rw [q, zero_add, Nat.cast_one, div_one,
      div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
    rfl
  have hlo : quantumInfo T.kraus ≤ (solve s).val + 1 := by
    refine csSup_le ?_ ?_
    · exact ⟨_, maximallyMixed _, rfl⟩
    rintro _ ⟨ρ,rfl⟩
    exact coherent_le_solve he ρ
  have hhi : (solve s).val ≤ quantumInfo T.kraus + 1 :=
    best_le (add_nonneg (quantumInfo_nonneg T.kraus) zero_le_one) (fun t _ => score_le he t)
  rw [hq, abs_le]
  constructor <;> linarith

end Net

/-- A total algorithm on matrix codes, with the stated error on every valid input. -/
theorem quantum_nat_unit : ∃ f : MatrixCode → Fraction, Computable f ∧
    ∀ s T, Encodes s T → |(f s).val - T.q 0 * Real.log 2| ≤ 1 := by
  exact ⟨Net.solve, Net.solve_rec.to_comp, fun _ _ he => Net.accuracy he⟩

end Noncomputability.Advances
end
end

open Noncomputability

theorem solution : ∃ f : MatrixCode → Fraction, Computable f ∧
    ∀ s T, Encodes s T → |(f s).val - T.q 0 * Real.log 2| ≤ 1 :=
  @Noncomputability.Advances.quantum_nat_unit
