-- Prove2me | solution 1 for GlobalTheory.SizeSubToQuot.size_ineq_sub_to_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:12:08.286159+00:00
-- url     : https://prove2.me/submissions/657db978-0614-4bab-8378-a9c6216c10e0

import Mathlib
import Definitions.hex_89.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SubquotientSizeInequality
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_10.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFramesSubspace
import Theorems.hex_3d.hex_41.Thm_GlobalTheory_SizeSubToQuot_ptAt_mem_spanAt
import Theorems.hex_e9.hex_2b.Thm_GlobalTheory_SizeSubToQuot_size_ineq_to_quot
import Theorems.hex_89.hex_ed.Thm_Formalism_HN_PlaceOperatorNorms_fcoord_map
import Theorems.hex_3d.hex_d5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SubquotientSizeInequality_norm_ptAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HN Matrix NumberField Finset GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality
noncomputable section
open GlobalTheory GlobalTheory.SizeSubToQuot
namespace GlobalTheory.SizeSubToQuot
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (n : ℕ) (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ), (∀ v, IsUnit (X v).det) → ∀ (φ : Matrix (Fin n) (Fin n) K) (A B B' : Submodule (𝓞 K) (Fin n → K)), A.FG → B.FG → IsSat (Formalism.HermitianLatticesTheory.realize (Pi.basisFun K (Fin n)) X) B B' → (∀ y ∈ A, φ *ᵥ y ∈ B) → (∃ y ∈ A, φ *ᵥ y ∉ B') → ∀ lo hi : ℝ, 0 < lo → (∀ N, B' < N → N ≤ B → lo ≤ sizeQ (Pi.basisFun K (Fin n)) X N B') → largestSize (Pi.basisFun K (Fin n)) X A ≤ hi → ∀ c : InfinitePlace K → ℝ, (∀ v, 0 ≤ c v) → (∀ v, ∀ u ∈ spanAt (Pi.basisFun K (Fin n)) X v A, Metric.infDist (Matrix.toEuclideanLin ((X v)⁻¹ * φ.map v.embedding * X v) u) (spanAt (Pi.basisFun K (Fin n)) X v B' : Set (EuclideanSpace ℂ (Fin n))) ≤ c v * ‖u‖) → lo / hi ≤ (∏ v, c v) ^ ((1 : ℝ) / (nPl K : ℝ)) := by
  intro K _ _ _ _ n X hX φ A B B' hA hB hS hAB hne lo hi hlo hl hh c hc hn
  refine size_ineq_to_quot (Pi.basisFun K (Fin n)) X hX (Matrix.toLin' φ) hA hB hS hAB hne hlo hl hh c hc
    fun v y hy => ?_
  have h := hn v _ (ptAt_mem_spanAt (Pi.basisFun K (Fin n)) X A v hy)
  rw [norm_ptAt] at h
  refine le_trans (le_of_eq ?_) h
  unfold distAt ptAt
  rw [PlaceOperatorNorms.fcoord_map (Pi.basisFun K (Fin n)) X (Pi.basisFun K (Fin n)) X hX v,
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  rfl
end GlobalTheory.SizeSubToQuot
