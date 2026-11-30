-- Prove2me | solution 1 for GlobalTheory.SUCong.RingUnr.goodRing_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:14:05.116749+00:00
-- url     : https://prove2.me/submissions/5f3402a1-572a-41f5-b3fb-28c7ef812a2a

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_78.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapEqZeroIff
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSubConjNotMem
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_09.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingGoodAtUniformizer
import Theorems.hex_5b.hex_14.Thm_GlobalTheory_SUCong_RingUnr_sig_sig
import Theorems.hex_89.hex_0c.Thm_GlobalTheory_SUCong_RingUnr_sig_iota
import Theorems.hex_76.hex_f4.Thm_GlobalTheory_SUCong_RingUnr_tmul_algebraMap
import Theorems.hex_b6.hex_a9.Thm_GlobalTheory_SUCong_RingUnr_iota_mem
import Theorems.hex_2f.hex_22.Thm_GlobalTheory_SUCong_RingUnr_coe_mem
import Theorems.hex_11.hex_3a.Thm_GlobalTheory_SUCong_RingUnr_sig_mem
import Theorems.hex_bc.hex_64.Thm_GlobalTheory_SUCong_RingUnr_exists_w
import Theorems.hex_6d.hex_ea.Thm_GlobalTheory_SUCong_RingUnr_valued_unif
import Theorems.hex_13.hex_a4.Thm_GlobalTheory_SUCong_RingUnr_div_mem_of_lt
import Theorems.hex_8c.hex_31.Thm_GlobalTheory_SUCong_RingUnr_fixed_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d2.hex_d5.Thm_GlobalTheory_SUCong_LevKer_mem_piIdeal_iff
import Theorems.hex_82.hex_31.Thm_GroundTheory_Global_natCard_residueField_adicCompletionIntegers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
noncomputable section
open GlobalTheory GlobalTheory.SUCong GlobalTheory.SUCong.RingUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} (v : HeightOneSpectrum (𝓞 F))
local notation "A" => Fv F v ⊗[F] E
local notation "O" => v.adicCompletionIntegers F
namespace GlobalTheory.SUCong.RingUnr
theorem _root_.solution (h : IsCMExt F E σ) (hv : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryLatticeOrthogonal.UnramAt F E v) (π : 𝓞 F)
    (hπ1 : π ∈ v.asIdeal) (hπ2 : π ∉ v.asIdeal ^ 2) :
    GoodRing (intA (E := E) v) (sigR (Fv F v) σ) ((1 : Fv F v) ⊗ₜ[F] algebraMap F E (π : F))
      (Ideal.absNorm v.asIdeal) := by
  obtain ⟨w, hw, hw1, u, hu, hwu⟩ := exists_w v h hv
  have hσσ := sig_sig v h
  set πF := algebraMap F (Fv F v) (π : F) with hπF
  have hπ0 : πF ≠ 0 := by
    intro h0
    have h1 := valued_unif v hπ1 hπ2
    rw [← hπF, h0, map_zero] at h1
    exact WithZero.zero_ne_coe h1
  have hϖ : (1 : Fv F v) ⊗ₜ[F] algebraMap F E (π : F) = algebraMap (Fv F v) A πF := by
    rw [tmul_algebraMap, one_mul]
  rw [hϖ]
  have hinj : Function.Injective (algebraMap (Fv F v) A) := (algebraMap (Fv F v) A).injective
  have hϖS : algebraMap (Fv F v) A πF ∈ intA (E := E) v := iota_mem v (coe_mem v π)
  have hnzd : ∀ a : A, algebraMap (Fv F v) A πF * a = 0 → a = 0 := fun a ha => by
    have e : algebraMap (Fv F v) A πF⁻¹ * (algebraMap (Fv F v) A πF * a) = a := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hπ0, map_one, one_mul]
    rw [← e, ha, mul_zero]
  have hσw : sigR (Fv F v) σ w = 1 - w := by linear_combination hw1
  have hσu : sigR (Fv F v) σ u = -u := by
    have h' : (sigR (Fv F v) σ w - w) * sigR (Fv F v) σ u = 1 := by
      have := congrArg (sigR (Fv F v) σ) hwu
      rwa [map_mul, map_sub, hσσ, map_one] at this
    linear_combination (-sigR (Fv F v) σ u) * hwu + (-u) * h'
  refine ⟨hσσ, fun s hs => sig_mem v h hs, hϖS, sig_iota v πF, hnzd,
    ⟨w, hw, hw1, ⟨u, hu, hwu⟩, fun s hs => ?_⟩, fun a ha hfix hnot => ?_, ?_⟩
  · have hb : (s - sigR (Fv F v) σ s) * u ∈ intA (E := E) v :=
      mul_mem (sub_mem hs (sig_mem v h hs)) hu
    have hbfix : sigR (Fv F v) σ ((s - sigR (Fv F v) σ s) * u) = (s - sigR (Fv F v) σ s) * u := by
      rw [map_mul, map_sub, hσσ, hσu]; ring
    refine ⟨s - (s - sigR (Fv F v) σ s) * u * w, sub_mem hs (mul_mem hb hw),
      (s - sigR (Fv F v) σ s) * u, hb, ?_, hbfix, by ring⟩
    rw [map_sub, map_mul, hbfix, hσw]
    linear_combination (s - sigR (Fv F v) σ s) * hwu + (s - sigR (Fv F v) σ s) * u * hσw
  · obtain ⟨c, hc, rfl⟩ := fixed_mem v h hw hw1 ha hfix
    have hc1 : ¬ Valued.v c < 1 := fun hlt => hnot ⟨algebraMap (Fv F v) A (c * πF⁻¹),
      iota_mem v (div_mem_of_lt v hπ1 hπ2 hlt), by
        rw [pow_one, ← map_mul]
        congr 1
        field_simp⟩
    have hcv : Valued.v c = 1 :=
      le_antisymm ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).1 hc) (not_lt.1 hc1)
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hcv
      exact zero_ne_one hcv
    refine ⟨algebraMap (Fv F v) A c⁻¹, iota_mem v ?_, by rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hcv, inv_one]
  · let ψ : O →+* intA (E := E) v :=
      ((algebraMap (Fv F v) A).comp (v.adicCompletionIntegers F).subtype).codRestrict (intA (E := E) v)
        (fun c => iota_mem v c.2)
    let φ : O →+* Res (intA (E := E) v) (algebraMap (Fv F v) A πF) := (Ideal.Quotient.mk _).comp ψ
    have hred : ∀ c : O, red (intA (E := E) v) (algebraMap (Fv F v) A πF) (algebraMap (Fv F v) A c) = φ c := by
      intro c
      unfold red
      rw [dif_pos (iota_mem v c.2)]
      rfl
    have hset : ∀ x, (∃ a ∈ intA (E := E) v, sigR (Fv F v) σ a = a ∧
        x = red (intA (E := E) v) (algebraMap (Fv F v) A πF) a) ↔ x ∈ φ.range := by
      intro x
      constructor
      · rintro ⟨a, ha, hfix, rfl⟩
        obtain ⟨c, hc, rfl⟩ := fixed_mem v h hw hw1 ha hfix
        exact ⟨⟨c, hc⟩, (hred ⟨c, hc⟩).symm⟩
      · rintro ⟨c, rfl⟩
        exact ⟨_, iota_mem v c.2, sig_iota v _, (hred c).symm⟩
    have hker : RingHom.ker φ = IsLocalRing.maximalIdeal O := by
      ext c
      rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
      have hc1 : Valued.v (c : Fv F v) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).1 c.2
      show Ideal.Quotient.mk _ (ψ c) = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, GlobalTheory.SUCong.LevKer.mem_piIdeal_iff _ _ hϖS]
      constructor
      · rintro ⟨t, ht, e⟩
        have e' : (ψ c : A) = algebraMap (Fv F v) A c := rfl
        rw [e'] at e
        have htfix : sigR (Fv F v) σ t = t := by
          have := congrArg (sigR (Fv F v) σ) e
          rw [sig_iota, map_mul, sig_iota, e] at this
          exact (sub_eq_zero.1 (hnzd _ (by rw [mul_sub, ← this, sub_self]))).symm
        obtain ⟨c', hc', rfl⟩ := fixed_mem v h hw hw1 ht htfix
        rw [← map_mul] at e
        have e2 := hinj e
        intro hv1
        have hle : Valued.v (c' : Fv F v) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).1 hc'
        have : Valued.v (c : Fv F v) ≤ WithZero.exp (-1 : ℤ) := by
          rw [e2, map_mul, valued_unif v hπ1 hπ2]
          calc WithZero.exp (-1 : ℤ) * Valued.v c' ≤ WithZero.exp (-1 : ℤ) * 1 := by gcongr
            _ = _ := mul_one _
        rw [hv1] at this
        exact absurd this (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
      · intro hne
        have hlt : Valued.v (c : Fv F v) < 1 := lt_of_le_of_ne hc1 hne
        refine ⟨algebraMap (Fv F v) A ((c : Fv F v) * πF⁻¹), iota_mem v (div_mem_of_lt v hπ1 hπ2 hlt), ?_⟩
        show algebraMap (Fv F v) A c = _
        rw [← map_mul]
        congr 1
        field_simp
    calc Nat.card {x : Res (intA (E := E) v) (algebraMap (Fv F v) A πF) // ∃ a ∈ intA (E := E) v,
          sigR (Fv F v) σ a = a ∧ x = red (intA (E := E) v) (algebraMap (Fv F v) A πF) a}
        = Nat.card φ.range := Nat.card_congr (Equiv.subtypeEquivRight hset)
      _ = Nat.card (O ⧸ RingHom.ker φ) := Nat.card_congr (RingHom.quotientKerEquivRange φ).toEquiv.symm
      _ = Nat.card (IsLocalRing.ResidueField O) := by rw [hker]; rfl
      _ = Ideal.absNorm v.asIdeal := GroundTheory.Global.natCard_residueField_adicCompletionIntegers v
end GlobalTheory.SUCong.RingUnr
