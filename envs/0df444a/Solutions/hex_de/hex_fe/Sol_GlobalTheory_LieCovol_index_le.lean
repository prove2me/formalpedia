-- Prove2me | solution 1 for GlobalTheory.LieCovol.index_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:19:07.951074+00:00
-- url     : https://prove2.me/submissions/3762ec76-26ab-43e7-83f4-caaf38a5f51e

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol
namespace GlobalTheory.LieCovol
theorem _root_.solution (K : Type) [Field K] [NumberField K] (R S : Type) [Fintype R] [Fintype S] [DecidableEq S]
    (A : Matrix S R (𝓞 K)) (D : Matrix S S (𝓞 K)) (hD : D.det ≠ 0) :
    ∃ H : AddSubgroup (R → 𝓞 K), (∀ x, x ∈ H ↔ ∃ z, A *ᵥ x + D *ᵥ z = 0) ∧ H.index ≠ 0 ∧
      (H.index : ℝ) ≤ ∏ w : InfinitePlace K, w (D.det : 𝓞 K) ^ w.mult := by
  classical
  let gD : (S → 𝓞 K) →ₗ[ℤ] (S → 𝓞 K) := (Matrix.toLin' D).restrictScalars ℤ
  let fA : (R → 𝓞 K) →+ (S → 𝓞 K) := (Matrix.toLin' A).toAddMonoidHom
  let N : AddSubgroup (S → 𝓞 K) := (LinearMap.range gD).toAddSubgroup
  have hgD : ∀ z, gD z = D *ᵥ z := fun z => rfl
  have hfA : ∀ x, fA x = A *ᵥ x := fun x => rfl
  have hinj : Function.Injective gD := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    rw [hgD] at hz
    have h2 : D.det • z = 0 := by
      calc D.det • z = (D.det • (1 : Matrix S S (𝓞 K))) *ᵥ z := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = D.adjugate *ᵥ (D *ᵥ z) := by rw [← Matrix.adjugate_mul, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hz, Matrix.mulVec_zero]
    exact (smul_eq_zero.mp h2).resolve_left hD
  have hdet : LinearMap.det gD = Algebra.norm ℤ D.det := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin']
  let e : (S → 𝓞 K) ≃ₗ[ℤ] LinearMap.range gD := LinearEquiv.ofInjective gD hinj
  have hN : N.index = (Algebra.norm ℤ D.det).natAbs := by
    have h1 := Submodule.natAbs_det_equiv (LinearMap.range gD) e
    calc N.index = Nat.card ((S → 𝓞 K) ⧸ LinearMap.range gD) := rfl
      _ = _ := h1.symm
      _ = (LinearMap.det gD).natAbs := by
        congr 2
      _ = _ := by rw [hdet]
  have hN0 : N.index ≠ 0 := by
    rw [hN, Int.natAbs_ne_zero]
    exact Algebra.norm_ne_zero_iff.mpr hD
  have hdvd : (N.comap fA).index ∣ N.index := by
    rw [AddSubgroup.index_comap]
    exact AddSubgroup.relIndex_dvd_index_of_normal _ _
  refine ⟨N.comap fA, ?_, ?_, ?_⟩
  · intro x
    rw [AddSubgroup.mem_comap]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨-z, ?_⟩
      rw [Matrix.mulVec_neg, ← hgD, hz, hfA, add_neg_cancel]
    · rintro ⟨z, hz⟩
      refine ⟨-z, ?_⟩
      rw [LinearMap.map_neg, hgD, hfA]
      exact (neg_eq_of_add_eq_zero_right (by rw [add_comm]; exact hz))
  · exact fun h0 => hN0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd))
  · have hle : ((N.comap fA).index : ℝ) ≤ N.index := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdvd
    refine hle.trans (le_of_eq ?_)
    rw [NumberField.InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, hN, Nat.cast_natAbs]
    push_cast
    rfl
end GlobalTheory.LieCovol
