-- Prove2me | solution 1 for HKOT23.FiniteSampler.haar_chain_gap_for_balanced_representation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:20:10.855592+00:00
-- url     : https://prove2.me/submissions/d1c79ead-8855-43b0-bdce-a2b85dda9243

import Mathlib
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Theorems.hex_b0.hex_f5.Thm_HKOT23_FiniteSampler_balanced_moment_representation
import Theorems.hex_fd.hex_b3.Thm_ConstGapCircuits_unitary_chain_gap

set_option autoImplicit false
set_option linter.all false

open Matrix HKOT23 HKOT23.FiniteSampler ConstGapCircuits

private def reindexUnitary {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) : Matrix.unitaryGroup I ℂ →* Matrix.unitaryGroup J ℂ where
  toFun := fun U => ⟨Matrix.reindex e e U.val, by
    rw [Matrix.mem_unitaryGroup_iff]
    have h : U.val*U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
    have Hstar : (Matrix.reindex e e U.val)ᴴ = Matrix.reindex e e U.valᴴ := by ext i j; rfl
    change (Matrix.reindex e e U.val)*(Matrix.reindex e e U.val)ᴴ = _
    rw [Hstar]
    change (Matrix.reindexRingEquiv ℂ e U.val)*(Matrix.reindexRingEquiv ℂ e U.valᴴ) = _
    rw [← map_mul,h,map_one]⟩
  map_one' := Subtype.ext ((Matrix.reindexRingEquiv ℂ e).map_one)
  map_mul' U V := Subtype.ext ((Matrix.reindexRingEquiv ℂ e).map_mul U.val V.val)

private theorem unitary_reindex_continuous {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) : Continuous (reindexUnitary e) := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  change Continuous (fun U : Matrix.unitaryGroup I ℂ => U.val (e.symm i) (e.symm j))
  exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)

private def suUnitary (b : ℕ) : SU b →* Matrix.unitaryGroup (ConstGapCircuits.Qubits b) ℂ where
  toFun := fun U => ⟨U.val,(Matrix.mem_specialUnitaryGroup_iff.mp U.property).1⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem solution (b k : ℕ) (hb : 2 ≤ b) (e : ConstGapCircuits.Qubits b ≃ Fin (2^b)) :
    ∃ (ρ : ConstGapCircuits.UnitaryRep (SU b))
      (s : MomentIndex (2^b) k ≃ Fin ρ.dim),
      (∀ U : SU b, (ρ.hom U).val =
        Matrix.reindex s s (tpeMomentMatrix (k:=k) (Matrix.reindex e e U.val))) ∧
      ConstGapCircuits.opNorm
        (ConstGapCircuits.chainProjector b ConstGapCircuits.localUnitary ρ -
          ConstGapCircuits.invariantProjector ρ) ≤
          1 - 1/(9*(2:ℝ)^45*((b-1:ℕ):ℝ)) := by
  obtain ⟨T,hT,hval⟩ := balanced_moment_representation (2^b) k
  let I := MomentIndex (2^b) k
  let s := Fintype.equivFin I
  let V := (reindexUnitary e).comp (suUnitary b)
  have hc : Continuous (suUnitary b) := continuous_induced_rng.mpr continuous_subtype_val
  let ρ : ConstGapCircuits.UnitaryRep (SU b) :=
    ⟨Fintype.card I,(reindexUnitary s).comp (T.comp V),
      (unitary_reindex_continuous s).comp (hT.comp ((unitary_reindex_continuous e).comp hc))⟩
  refine ⟨ρ,s,?_,(ConstGapCircuits.unitary_chain_gap b hb ρ).1⟩
  intro U
  change Matrix.reindex s s (T (V U)).val = _
  rw [hval]
  rfl
