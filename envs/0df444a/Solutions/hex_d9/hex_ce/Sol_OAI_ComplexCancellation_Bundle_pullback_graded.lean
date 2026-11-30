-- Prove2me | solution 1 for OAI.ComplexCancellation.Bundle.pullback_graded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T21:28:31.53681+00:00
-- url     : https://prove2.me/submissions/939d84f6-a9e2-4ab1-a8e3-56bf7d156077

-- Generated from openai/math@1581d4c lean/OAI/Algebra/AffineCancellation/BundleGrading.lean:L33-L52
-- (upload_full_project.md Phase 4): solution for node OAI.ComplexCancellation.Bundle.pullback_graded. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_f5.hex_4a.Def_ComplexCancellation
import Definitions.hex_43.hex_17.Def_OAI_Algebra_AffineCancellation_CylinderShift
import Definitions.hex_ec.hex_06.Def_OAI_Algebra_AffineCancellation_CylinderMaps
import Definitions.hex_5d.hex_12.Def_OAI_Algebra_AffineCancellation_Cylinder
import Definitions.hex_85.hex_9c.Def_OAI_Algebra_AffineCancellation_Dimension
import Definitions.hex_c5.hex_65.Def_OAI_Algebra_AffineCancellation_FactorDerivation
import Definitions.hex_74.hex_20.Def_OAI_Algebra_AffineCancellation_Orbit
import Definitions.hex_89.hex_b1.Def_OAI_Algebra_AffineCancellation_Order
import Definitions.hex_1e.hex_f6.Def_OAI_Algebra_AffineCancellation_LaurentDerivation
import Definitions.hex_5d.hex_ab.Def_OAI_Algebra_AffineCancellation_Clearing
import Definitions.hex_d5.hex_a8.Def_OAI_Algebra_AffineCancellation_GradedLND
import Definitions.hex_cc.hex_dd.Def_OAI_Algebra_AffineCancellation_QuotientGrading
import Definitions.hex_d8.hex_18.Def_OAI_Algebra_AffineCancellation_QuotientDerivation
import Definitions.hex_fa.hex_9a.Def_OAI_Algebra_AffineCancellation_Determinant
import Definitions.hex_78.hex_38.Def_OAI_Algebra_AffineCancellation_DeterminantRigidity
import Definitions.hex_f9.hex_bf.Def_OAI_Algebra_AffineCancellation_Quadric
import Definitions.hex_27.hex_75.Def_OAI_Algebra_AffineCancellation_Degeneration
import Definitions.hex_a8.hex_35.Def_OAI_Algebra_AffineCancellation_Rees
import Definitions.hex_d1.hex_70.Def_OAI_Algebra_AffineCancellation_ReesReduction
import Definitions.hex_99.hex_24.Def_OAI_Algebra_AffineCancellation_ReesDerivation
import Definitions.hex_44.hex_05.Def_OAI_Algebra_AffineCancellation_DegenerationGrading
import Definitions.hex_d2.hex_00.Def_OAI_Algebra_AffineCancellation_ReesGrading
import Definitions.hex_a7.hex_64.Def_OAI_Algebra_AffineCancellation_PositiveInvariant
import Definitions.hex_60.hex_4a.Def_OAI_Algebra_AffineCancellation_RelativeClearing
import Definitions.hex_45.hex_80.Def_OAI_Algebra_AffineCancellation_FractionDerivation
import Definitions.hex_d9.hex_f7.Def_OAI_Algebra_AffineCancellation_DifferentialSlice
import Definitions.hex_43.hex_1b.Def_OAI_Algebra_AffineCancellation_RationalSlice
import Definitions.hex_39.hex_1c.Def_OAI_Algebra_AffineCancellation_PolynomialSlice
import Definitions.hex_af.hex_92.Def_OAI_Algebra_AffineCancellation_Modification
import Definitions.hex_52.hex_6b.Def_OAI_Algebra_AffineCancellation_Bundle
import Definitions.hex_b1.hex_bc.Def_OAI_Algebra_AffineCancellation_ModificationGrading
import Definitions.hex_c8.hex_08.Def_OAI_Algebra_AffineCancellation_PolynomialDerivation
import Definitions.hex_42.hex_10.Def_OAI_Algebra_AffineCancellation_Extraction
import Definitions.hex_85.hex_87.Def_OAI_Algebra_AffineCancellation_PositiveObstruction
import Definitions.hex_02.hex_f4.Def_OAI_Algebra_AffineCancellation_TorsorFrame
import Definitions.hex_4c.hex_a8.Def_OAI_Algebra_AffineCancellation_TorsorInverse
import Definitions.hex_4c.hex_7d.Def_OAI_Algebra_AffineCancellation_ReplicaLift
import Definitions.hex_8b.hex_08.Def_OAI_Algebra_AffineCancellation_LaurentEuler
import Definitions.hex_56.hex_5a.Def_OAI_Algebra_AffineCancellation_Intertwining
import Theorems.hex_61.hex_38.Thm_OAI_ComplexCancellation_GradedMap_mvpolynomial

-- ---- from OAI.Algebra.AffineCancellation.ModificationGrading ----
namespace OAI

noncomputable section

namespace ComplexCancellation.AffineModification
open MvPolynomial
variable (R : Type*) [CommRing R] (v : R)
attribute [local instance] MvPolynomial.weightedGradedAlgebra
lemma coefficient_mem (r : R) : algebraMap R (T R v) r ∈ pieces R v 0 :=
  ⟨C r,isWeightedHomogeneous_C _ _,(π R v).commutes r⟩
lemma τ_mem : τ R v ∈ pieces R v (-1) := ⟨X 0,isWeightedHomogeneous_X R weight 0,rfl⟩
lemma V_mem : V R v ∈ pieces R v 2 := ⟨X 1,isWeightedHomogeneous_X R weight 1,rfl⟩
end ComplexCancellation.AffineModification

end

end OAI

-- ---- from OAI.Algebra.AffineCancellation.BundleGrading ----
namespace OAI

noncomputable section

namespace ComplexCancellation.Bundle
open Determinant
lemma j_mem (r : T) : j r ∈ valuationPieces 0 := AffineModification.coefficient_mem T v r
lemma τ_mem : τ ∈ valuationPieces (-1) := AffineModification.τ_mem T v
lemma V_mem : V ∈ valuationPieces 2 := AffineModification.V_mem T v
lemma pullback_graded (i : ℤ) (r : Degeneration.G) (hr : r ∈ Degeneration.pieces i) :
    pullback r ∈ valuationPieces i := by
  obtain ⟨p,hp,rfl⟩ := hr
  change pullback (Degeneration.π p) ∈ valuationPieces i
  rw [pullback_π]
  apply GradedMap.mvpolynomial valuationPieces Degeneration.weight eval _ hp
  intro z
  fin_cases z
  · change eval (MvPolynomial.X 0) ∈ valuationPieces (-1)
    simpa only [eval,MvPolynomial.aeval_X,values,Matrix.cons_val_zero] using τ_mem
  · change eval (MvPolynomial.X 1) ∈ valuationPieces 0
    simpa only [eval,MvPolynomial.aeval_X,values,Matrix.cons_val_one,Matrix.cons_val_zero] using j_mem (inclusion Quadric.s)
  · change eval (MvPolynomial.X 2) ∈ valuationPieces 0
    simpa only [eval,MvPolynomial.aeval_X,values,Matrix.cons_val] using j_mem Determinant.u
  · change eval (MvPolynomial.X 3) ∈ valuationPieces 2
    have h := SetLike.mul_mem_graded (j_mem C₁) V_mem
    simpa only [zero_add,eval,MvPolynomial.aeval_X,values,Matrix.cons_val] using h
  · change eval (MvPolynomial.X 4) ∈ valuationPieces 2
    have h := SetLike.mul_mem_graded (j_mem (b^2)) V_mem
    simpa only [zero_add,eval,MvPolynomial.aeval_X,values,Matrix.cons_val] using h
end ComplexCancellation.Bundle

end

end OAI

-- ---- platform node ----
open OAI OAI.ComplexCancellation OAI.ComplexCancellation.Bundle
open Determinant


theorem solution : type_of% @_root_.OAI.ComplexCancellation.Bundle.pullback_graded := @_root_.OAI.ComplexCancellation.Bundle.pullback_graded
