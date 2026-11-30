-- Prove2me | solution 1 for GlobalTheory.DegCnt.MidLayer.exists_gen_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:51:46.486879+00:00
-- url     : https://prove2.me/submissions/aa258206-f89c-44f4-b1e7-bfb5fecac81b

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.MidLayer
theorem _root_.solution (n : ℕ) (hn : n ≠ 0) (A : Submodule (𝓞 K) K) (hA : A.FG) :
    ∃ x ∈ A, ∀ t ∈ A, ∃ a : 𝓞 K, ∃ t' ∈ A, t = a • x + n • t' := by
  classical
  obtain ⟨d, hd, hdA⟩ := FractionalIdeal.isFractional_of_fg (S := (𝓞 K)⁰) hA
  have hd0 : algebraMap (𝓞 K) K d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (nonZeroDivisors.ne_zero hd)
  let f : 𝓞 K →ₗ[𝓞 K] K :=
    (LinearMap.mulRight (𝓞 K) (algebraMap (𝓞 K) K d)⁻¹) ∘ₗ Algebra.linearMap (𝓞 K) K
  have hf : ∀ b, f b = algebraMap (𝓞 K) K b * (algebraMap (𝓞 K) K d)⁻¹ := fun b => rfl
  let I : Ideal (𝓞 K) := A.comap f
  have hsurj : ∀ t ∈ A, ∃ b ∈ I, f b = t := by
    intro t ht
    obtain ⟨b, hb⟩ := RingHom.mem_rangeS.1 (hdA t ht)
    have hfb : f b = t := by
      rw [hf, hb, Algebra.smul_def, mul_comm (algebraMap (𝓞 K) K d) t, mul_assoc,
        mul_inv_cancel₀ hd0, mul_one]
    refine ⟨b, ?_, hfb⟩
    show f b ∈ A
    rw [hfb]
    exact ht
  by_cases hA0 : ∀ t ∈ A, t = 0
  · refine ⟨0, A.zero_mem, fun t ht => ⟨0, 0, A.zero_mem, ?_⟩⟩
    simp [hA0 t ht]
  push Not at hA0
  obtain ⟨t0, ht0, ht00⟩ := hA0
  obtain ⟨b0, hb0, hfb0⟩ := hsurj t0 ht0
  have hI : I ≠ ⊥ := by
    intro h
    have hb : b0 ∈ (⊥ : Ideal (𝓞 K)) := h ▸ hb0
    rw [Ideal.mem_bot] at hb
    apply ht00
    rw [← hfb0, hb, map_zero]
  have hn' : ((n : 𝓞 K)) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hJ : Ideal.span {(n : 𝓞 K)} * I ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, not_or, Ideal.span_singleton_eq_bot]
    exact ⟨hn', hI⟩
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_sup_span_eq (I := Ideal.span {(n : 𝓞 K)} * I) (J := I) (Ideal.mul_le.2 fun a _ b hb => I.mul_mem_left a hb) (by rwa [Ideal.zero_eq_bot])
  have hyI : y ∈ I := by
    rw [← hy]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)
  refine ⟨f y, hyI, fun t ht => ?_⟩
  obtain ⟨b, hb, rfl⟩ := hsurj t ht
  rw [← hy] at hb
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hb
  obtain ⟨z, hz, rfl⟩ := (Ideal.mem_span_singleton_mul).1 hu
  obtain ⟨a, rfl⟩ := (Ideal.mem_span_singleton').1 hw
  refine ⟨a, f z, hz, ?_⟩
  have e1 : f ((n : 𝓞 K) * z) = n • f z := by
    rw [← smul_eq_mul, map_smul, Nat.cast_smul_eq_nsmul]
  have e2 : f (a * y) = a • f y := by rw [← smul_eq_mul, map_smul]
  rw [map_add, e1, e2, add_comm]
end GlobalTheory.DegCnt.MidLayer
