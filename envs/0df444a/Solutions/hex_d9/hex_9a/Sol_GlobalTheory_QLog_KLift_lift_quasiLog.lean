-- Prove2me | solution 1 for GlobalTheory.QLog.KLift.lift_quasiLog
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:26:29.593939+00:00
-- url     : https://prove2.me/submissions/7d94ec6c-a3ba-4dc3-b522-a10a38a287c6

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealSubstOfConstantCoeffZero
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftQuasiLogarithmAlongPdThickening
import Theorems.hex_9b.hex_83.Thm_GlobalTheory_QLog_KLift_const_map
import Theorems.hex_c5.hex_ae.Thm_GlobalTheory_QLog_KLift_constantCoeff_coboundaryOne_zero_of_constCoeff
import Theorems.hex_29.hex_48.Thm_GlobalTheory_QLog_KLift_dIn_map
import Theorems.hex_e4.hex_dc.Thm_GlobalTheory_QLog_KLift_dIn_sub
import Theorems.hex_30.hex_c3.Thm_GlobalTheory_QLog_KLift_formalGroupLawCoboundaryTwo_sub
import Theorems.hex_a6.hex_32.Thm_GlobalTheory_QLog_KLift_formalGroupLawCoboundaryTwo_zero
import Theorems.hex_3e.hex_f9.Thm_GlobalTheory_QLog_KLift_in_add
import Theorems.hex_97.hex_a6.Thm_GlobalTheory_QLog_KLift_in_ker
import Theorems.hex_41.hex_44.Thm_GlobalTheory_QLog_KLift_in_map
import Theorems.hex_4f.hex_08.Thm_GlobalTheory_QLog_KLift_in_mono
import Theorems.hex_89.hex_5d.Thm_GlobalTheory_QLog_KLift_in_sub
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_QLog_KLift_kerQ
import Theorems.hex_76.hex_b3.Thm_GlobalTheory_QLog_KLift_ker_of_alg
import Theorems.hex_fe.hex_6f.Thm_GlobalTheory_QLog_KLift_lift_coeffs
import Theorems.hex_9e.hex_33.Thm_GlobalTheory_QLog_KLift_map_formalGroupLawCoboundaryOne_eq
import Theorems.hex_1f.hex_26.Thm_GlobalTheory_QLog_KLift_map_formalGroupLawCoboundaryTwo
import Theorems.hex_a8.hex_dd.Thm_GlobalTheory_QLog_KLift_map_swap
import Theorems.hex_78.hex_47.Thm_GlobalTheory_QLog_KLift_swap_sub
import Theorems.hex_08.hex_a8.Thm_GlobalTheory_QLog_KLift_swap_zero
import Theorems.hex_b7.hex_d3.Thm_GlobalTheory_QLog_KLift_zero_of
import Theorems.hex_2c.hex_c3.Thm_GlobalTheory_QLog_dIn_subst_up
import Theorems.hex_60.hex_91.Thm_GlobalTheory_T_divided_in_of_quasi_logarithm
import Theorems.hex_6a.hex_0c.Thm_GlobalTheory_T_formalGroupLawCoboundary_symmCocycle_mod
import Theorems.hex_67.hex_f4.Thm_GlobalTheory_T_swap_sub_in_of_cob2_in
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct
namespace GlobalTheory
namespace Katz
section Law
variable {R : Type} [CommRing R] {d e : ℕ} {τ : Type}
variable {R : Type} [CommRing R] {d e : ℕ} {τ : Type}
end Law
end Katz
end GlobalTheory
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.KLift
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ (C : Type) [CommRing C] [Algebra O C], IsFrame p C (RingHom.id O) → ∀ Θ : Q →+* C, (∀ b, Θ (algebraMap B Q b) = algebraMap O C (θ b)) → ∀ (g : MvPowerSeries (Fin d) C) (w : Fin d → B), QL (fun i => map θ (μ i)) ⊤ g → (∀ i, lin g i = algebraMap O C (θ (w i))) → ∃ f : MvPowerSeries (Fin d) Q, QL μ ⊤ f ∧ map Θ f = g ∧ ∀ i, lin f i = algebraMap B Q (w i) := by
  intro p _ B O Q _ _ _ _ θ F d μ hμ C _ _ G Θ hΘ g w hg hw
  have hμ' : IsLift (RingHom.id O) (fun i => map θ (μ i)) :=
    ⟨hμ.law.const, hμ.law.unit, hμ.law.comm, by simpa only [map_id, RingHom.id_apply] using hμ.law⟩
  have hgD : DIn (⊤ : Ideal O) g := GlobalTheory.T.divided_in_of_quasi_logarithm p O O C (RingHom.id O) G d _ hμ' ⊤ g hg
  obtain ⟨f₀, hf0c, hf0D, hf0Θ, hf0l⟩ := lift_coeffs F G hΘ g w hgD hg.1 hw
  have hμQ : ∀ i, constantCoeff (up Q μ i) = 0 := const_map _ μ hμ.const
  have hμC : ∀ i, constantCoeff (up C (fun i => map θ (μ i)) i) = 0 :=
    const_map _ _ (const_map θ μ hμ.const)
  have hΘμ : (fun i => map Θ (up Q μ i)) = up C (fun i => map θ (μ i)) := by
    have hc : Θ.comp (algebraMap B Q) = (algebraMap O C).comp θ := RingHom.ext hΘ
    funext i
    unfold up
    rw [← RingHom.comp_apply (map Θ), ← map_comp, ← RingHom.comp_apply (map (algebraMap O C)),
      ← map_comp, hc]
  set κ := cob1 (up Q μ) f₀ with hκ
  have hκΘ : map Θ κ = cob1 (up C (fun i => map θ (μ i))) g := by
    rw [hκ, map_formalGroupLawCoboundaryOne_eq Θ _ hμQ, hΘμ, hf0Θ]
  have hκD : DIn (⊤ : Ideal B) κ := by
    have hX : ∀ s : Fin d → Fin d ⊕ Fin d,
        (fun i => (X (s i) : MvPowerSeries (Fin d ⊕ Fin d) Q)) =
          up Q (fun i => (X (s i) : MvPowerSeries (Fin d ⊕ Fin d) B)) :=
      fun s => funext fun i => (map_X _ _).symm
    have h1 := (dIn_subst_up p B O Q θ F (Fin d) (Fin d ⊕ Fin d) ⊤ f₀ μ hf0D hμ.const).1
    have h2 := (dIn_subst_up p B O Q θ F (Fin d) (Fin d ⊕ Fin d) ⊤ f₀
      (fun i => (X (Sum.inl i) : MvPowerSeries (Fin d ⊕ Fin d) B)) hf0D
      (fun i => constantCoeff_X _)).1
    have h3 := (dIn_subst_up p B O Q θ F (Fin d) (Fin d ⊕ Fin d) ⊤ f₀
      (fun i => (X (Sum.inr i) : MvPowerSeries (Fin d ⊕ Fin d) B)) hf0D
      (fun i => constantCoeff_X _)).1
    rw [← hX Sum.inl] at h2
    rw [← hX Sum.inr] at h3
    exact dIn_sub (dIn_sub h1 h2) h3
  have dec : ∀ α, ∃ b : B, Θ (coeff α κ) = algebraMap O C (θ b) := by
    intro α
    obtain ⟨o, -, e⟩ := hg.2.2 α
    obtain ⟨b, rfl⟩ := F.surj o
    exact ⟨b, by rw [← coeff_map, hκΘ, e]⟩
  choose b hb using dec
  let K : MvPowerSeries (Fin d ⊕ Fin d) B := fun α => if α = 0 then 0 else b α
  have hK : ∀ α, coeff α K = if α = 0 then 0 else b α := fun _ => rfl
  have hκ0 : constantCoeff κ = 0 := constantCoeff_coboundaryOne_zero_of_constCoeff _ hμQ f₀ hf0c
  set κ₁ := κ - map (algebraMap B Q) K with hκ1
  have hκ1Θ : map Θ κ₁ = 0 := by
    ext α
    rw [coeff_map, hκ1, map_sub, coeff_map, map_sub, hΘ, hK]
    split_ifs with h
    · subst h
      rw [coeff_zero_eq_constantCoeff_apply, hκ0]
      simp
    · rw [hb α, sub_self, map_zero]
  obtain ⟨hcob2, hsym⟩ := GlobalTheory.T.formalGroupLawCoboundary_symmCocycle_mod p B O Q θ F d μ hμ ⊤ f₀ hf0D
  have hD1 : DIn (RingHom.ker θ) κ₁ := by
    intro α i
    obtain ⟨c, -, e⟩ := dIn_sub hκD (dIn_map K) α i
    refine ⟨c, RingHom.mem_ker.2 (ker_of_alg G hΘ c ?_), e⟩
    rw [← e, map_mul, map_natCast, ← coeff_map, hκ1Θ, map_zero, mul_zero]
  have hc1 : constantCoeff κ₁ = 0 := by
    rw [hκ1, map_sub, hκ0, ← coeff_zero_eq_constantCoeff_apply, coeff_map, hK, if_pos rfl,
      map_zero, sub_zero]
  have hJ : ∀ α, ∃ k : ℕ, ∃ c ∈ RingHom.ker θ, (p : Q) ^ k * coeff α κ₁ = algebraMap B Q c :=
    fun α => kerQ F G hΘ _ (by rw [← coeff_map, hκ1Θ, map_zero])
  have hupK2 : cob2 (up Q μ) (map (algebraMap B Q) K) = map (algebraMap B Q) (cob2 μ K) :=
    (map_formalGroupLawCoboundaryTwo _ μ hμ.const K).symm
  have hcob : In (RingHom.ker θ) (cob2 (up Q μ) κ₁) := by
    apply in_ker G hΘ
    · rw [hκ1, formalGroupLawCoboundaryTwo_sub _ hμQ, hupK2]
      exact in_sub (in_mono le_top hcob2) (in_map _)
    · rw [map_formalGroupLawCoboundaryTwo Θ _ hμQ, hΘμ, hκ1Θ, formalGroupLawCoboundaryTwo_zero _ hμC]
  have hsw : In (RingHom.ker θ) (swap κ₁ - κ₁) := by
    apply in_ker G hΘ
    · have : swap κ₁ - κ₁ = map (algebraMap B Q) (K - swap K) := by
        rw [hκ1, swap_sub, hsym, map_sub, ← map_swap]; ring
      rw [this]; exact in_map _
    · rw [map_sub, map_swap, hκ1Θ, swap_zero, sub_zero]
  obtain ⟨e, he0, hel, heJ, heN⟩ := GlobalTheory.T.swap_sub_in_of_cob2_in p B O Q θ F d μ hμ (RingHom.ker θ) (RingHom.ker θ)
    le_rfl κ₁ (Or.inr hD1) hc1 hJ hcob hsw
  have heΘ : map Θ e = 0 := by
    ext α
    obtain ⟨k, c, hc, e'⟩ := heJ α
    rw [coeff_map, zero_of G hΘ _ k c e' (RingHom.mem_ker.1 hc), map_zero]
  have hl : ∀ i, lin (f₀ - e) i = algebraMap B Q (w i) := fun i => by
    have h2 : lin e i = 0 := congrFun hel i
    have h1 := hf0l i
    simp only [lin] at h1 h2 ⊢
    rw [map_sub, h1, h2, sub_zero]
  have hsub : cob1 (up Q μ) (f₀ - e) = map (algebraMap B Q) K + (κ₁ - cob1 (up Q μ) e) := by
    have := formalCoboundary_add hμQ (f₀ - e) e
    rw [sub_add_cancel] at this
    rw [hκ1]
    linear_combination (-1 : MvPowerSeries (Fin d ⊕ Fin d) Q) * this
  refine ⟨f₀ - e, ⟨?_, fun i => ⟨w i, trivial, hl i⟩, ?_⟩, ?_, hl⟩
  · rw [map_sub, hf0c, he0, sub_zero]
  · rw [hsub]; exact in_add (in_map K) (in_mono le_top heN)
  · rw [map_sub, hf0Θ, heΘ, sub_zero]
