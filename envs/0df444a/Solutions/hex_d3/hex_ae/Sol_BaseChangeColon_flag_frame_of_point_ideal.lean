-- Prove2me | solution 1 for BaseChangeColon.flag_frame_of_point_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:27:32.044816+00:00
-- url     : https://prove2.me/submissions/d155ad19-3d54-48b3-9d39-af30529e0434

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProjIdealIndependentOfBasis
import Definitions.hex_f2.hex_08.Def_Development_WeilBound_CoreStatements_IdealCycleValues_FlagFrameOfPointIdeal
import Theorems.hex_26.hex_72.Thm_BaseChangeColon_intNumL_of_zero_mem
import Theorems.hex_72.hex_e8.Thm_BaseChangeColon_projIdeal_independent_of_basis
import Theorems.hex_2a.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isFlagFrame_scaledTriv_9910a8ec665d
import Theorems.hex_53.hex_92.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isTwistedDualGens_triv_b76841486ec8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open BaseChangeColon
namespace BaseChangeColon
theorem _root_.solution : NumericalSegre.Statement → ∀ (F : Type) [Field F] (Ω : Type) [Field Ω] [Algebra F Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (y : (Σ k, ι k) → Ω) (e : ℕ), IsMultiProjPrime (pointIdeal F y) → ringKrullDim (MRing ι F ⧸ pointIdeal F y) = ((e + Fintype.card K : ℕ) : WithBot ℕ∞) → ∀ (N : ℕ) (w : Module.Basis (Fin N) Ω (Fin N → Ω)) (b : Fin N → K → ℤ), IsFlagFrame y (scaledTrivBundle F (segreVec y) N (one_ne_zero (α := Ω))) w b → ∀ a : ℕ, 1 ≤ a → ∀ Y : List (K → ℤ), a + Y.length = e → ∑ α ∈ Finset.Nat.antidiagonalTuple N a, intNumL F (pointIdeal F y) (rootList (fun i => -b i) α ++ Y) = 0 := by
  intro hS F _ Ω _ _ K _ _ ι _ y e hP hd N w b hw a ha Y hY
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    exact Finset.sum_eq_zero fun α hα => by
      rw [Finset.Nat.mem_antidiagonalTuple] at hα
      simp at hα
  have ht : AlgebraicIndependent Ω
      ((IsScalarTower.toAlgHom Ω (MvPolynomial (Fin N) Ω) (FractionRing (MvPolynomial (Fin N) Ω))) ∘ X) :=
    (MvPolynomial.algebraicIndependent_X (Fin N) Ω).map'
      (IsFractionRing.injective (MvPolynomial (Fin N) Ω) (FractionRing (MvPolynomial (Fin N) Ω)))
  have h1 := hS F Ω K ι y e hP hd N hN _ _ w b hw N 0 _ (isTwistedDualGens_triv F y N) _ _ ht
    (N - 1 + a) Y (by omega)
  have h2 := hS F Ω K ι y e hP hd N hN _ _ _ _ (isFlagFrame_scaledTriv F y N (one_ne_zero (α := Ω))) N 0 _
    (isTwistedDualGens_triv F y N) _ _ ht (N - 1 + a) Y (by omega)
  rw [projIdeal_independent_of_basis F Ω K ι y N N _ w (scaledBasis N (one_ne_zero (α := Ω))) _ _ _ ht, h2,
    if_pos (Nat.le_add_right _ _), if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
  simp only [zero_sub] at h1
  rw [← h1]
  refine Finset.sum_eq_zero fun α hα => intNumL_of_zero_mem _ _ ?_
  rw [Finset.Nat.mem_antidiagonalTuple] at hα
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := α) (by omega)
  refine List.mem_append_left _ ?_
  unfold rootList
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_replicate.mpr ⟨hi, by simp⟩⟩
end BaseChangeColon
