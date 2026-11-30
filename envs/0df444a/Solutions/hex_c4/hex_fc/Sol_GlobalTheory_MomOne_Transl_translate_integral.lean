-- Prove2me | solution 1 for GlobalTheory.MomOne.Transl.translate_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:28:56.328212+00:00
-- url     : https://prove2.me/submissions/c0181314-757e-44d4-b1aa-232a9b1aebec

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeries
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_26.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartHatCoeffBounds
import Theorems.hex_89.hex_0b.Thm_GlobalTheory_MomOne_Transl_chord
import Theorems.hex_47.hex_d4.Thm_GlobalTheory_MomOne_Transl_disc_eq
import Theorems.hex_83.hex_a2.Thm_GlobalTheory_MomOne_Transl_y_int
import Theorems.hex_5c.hex_c4.Thm_GlobalTheory_MomOne_Transl_series
import Theorems.hex_d2.hex_7c.Thm_GlobalTheory_MomOne_Transl_hatHom_cst
import Theorems.hex_2e.hex_aa.Thm_GlobalTheory_MomOne_Transl_hatHom_congr
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_b4.Thm_GlobalTheory_MomOne_ChartXY_chart_xy
import Theorems.hex_95.hex_df.Thm_GlobalTheory_MomOne_Mdl_exists_pointHom
import Theorems.hex_35.hex_7c.Thm_GlobalTheory_MomOne_TaylorRead_hat_laws
import Theorems.hex_74.hex_f8.Thm_GlobalTheory_MomOne_uw_elliptic_flow
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Transl
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.Transl
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (M : Mdl q) (ℓ : ℂ_[q]⟦X⟧) (t : ℂ), M.Chart ℓ → ¬ M.Small t → Bd 1 (hat M.ι ℓ (fun z => M.x (z + t))) ∧ Bd 1 (hat M.ι ℓ (fun z => M.y (z + t))) ∧ ∀ r : ℝ, r < 1 → ∃ n, 0 < n ∧ r < ‖coeff n (hat M.ι ℓ (fun z => M.x (z + t)))‖ := by
  classical
  intro q _ M ℓ t hC hS
  obtain ⟨-, v, xs, ys, hv, -, hys, hv0, -, hys0, hU, hV, -, -⟩ := ChartXY.chart_xy q M ℓ hC
  obtain ⟨hOk, hℓ, -, -⟩ := hC
  obtain ⟨-, -, -, -, -, -, -, han, hsm⟩ := uw_elliptic_flow q M hOk
  obtain ⟨hu, hw, -, -, hev, -⟩ := hsm 0 (Or.inl (zero_mem _))
  obtain ⟨φ, -, -, hφ⟩ := Mdl.exists_pointHom q M hOk
  obtain ⟨-, h1, h2, h3, h4, h6, hΔ, -⟩ := hOk
  rw [Mdl.Small, not_or, not_lt] at hS
  obtain ⟨htL, hs⟩ := hS
  obtain ⟨ht0, hφt⟩ := hφ t htL
  set s₀ := M.ι (M.x t) with hs₀
  set t₀ := M.ι (M.y t) with ht₀
  have hs : s₀ ∈ intRing q := hs
  have h1 : M.W.a₁ ∈ intRing q := h1
  have h2 : M.W.a₂ ∈ intRing q := h2
  have h3 : M.W.a₃ ∈ intRing q := h3
  have h4 : M.W.a₄ ∈ intRing q := h4
  have h6 : M.W.a₆ ∈ intRing q := h6
  have ht : t₀ ∈ intRing q := y_int M.W ht0.1 h1 h2 h3 h4 h6 hs
  have n (m : ℕ) [m.AtLeastTwo] : (OfNat.ofNat m : ℂ_[q]) ∈ intRing q := ofNat_mem _ m
  obtain ⟨k, hkd⟩ : ∃ k, k = M.W.a₄ - M.W.a₁ * t₀ + 2 * M.W.a₂ * s₀ + 3 * s₀ ^ 2 := ⟨_, rfl⟩
  obtain ⟨p, hpd⟩ : ∃ p, p = 2 * t₀ + M.W.a₁ * s₀ + M.W.a₃ := ⟨_, rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g, g = 2 * M.W.a₆ + M.W.a₄ * s₀ - M.W.a₃ * t₀ - s₀ ^ 3 := ⟨_, rfl⟩
  obtain ⟨a, had⟩ : ∃ a, a = M.W.a₂ + 3 * s₀ := ⟨_, rfl⟩
  obtain ⟨b, hbd⟩ : ∃ b, b = M.W.a₁ ^ 2 + 4 * a := ⟨_, rfl⟩
  have hk : k ∈ intRing q := hkd ▸ add_mem (add_mem (sub_mem h4 (mul_mem h1 ht)) (mul_mem (mul_mem (n 2) h2) hs))
    (mul_mem (n 3) (pow_mem hs _))
  have hp : p ∈ intRing q := hpd ▸ add_mem (add_mem (mul_mem (n 2) ht) (mul_mem h1 hs)) h3
  have hg : g ∈ intRing q := hgd ▸ sub_mem (sub_mem (add_mem (mul_mem (n 2) h6) (mul_mem h4 hs)) (mul_mem h3 ht)) (pow_mem hs _)
  have ha : a ∈ intRing q := had ▸ add_mem h2 (mul_mem (n 3) hs)
  have hb : b ∈ intRing q := hbd ▸ add_mem (pow_mem h1 _) (mul_mem (n 4) ha)
  have hsh : AnalyticAt ℂ (fun z : ℂ => z + t) 0 := by fun_prop
  have hFa : AnalyticAt ℂ (fun z => M.x (z + t)) 0 :=
    AnalyticAt.comp_of_eq (han t htL).1 hsh (zero_add t)
  have hGa : AnalyticAt ℂ (fun z => M.y (z + t)) 0 :=
    AnalyticAt.comp_of_eq (han t htL).2 hsh (zero_add t)
  have hev2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z + t ∉ M.L.lattice := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    have : (M.L.lattice : Set ℂ)ᶜ ∈ 𝓝 (0 + t) := by
      rw [zero_add]; exact M.L.isClosed_lattice.isOpen_compl.mem_nhds htL
    exact hsh.continuousAt.preimage_mem_nhds this
  have key : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (M.x (z + t) - M.ι.symm s₀) * (M.u z - M.ι.symm s₀ * M.w z) ^ 2 =
        M.ι.symm k * (M.u z * M.w z) + M.ι.symm p * M.w z + M.ι.symm g * M.w z ^ 2 ∧
      M.y (z + t) * (M.u z - M.ι.symm s₀ * M.w z) = (1 + M.ι.symm t₀ * M.w z) * (M.x (z + t) - M.ι.symm s₀) -
        (M.ι.symm t₀ + M.ι.symm M.W.a₁ * M.x (z + t) + M.ι.symm M.W.a₃) * (M.u z - M.ι.symm s₀ * M.w z) := by
    filter_upwards [hev, hev2] with z ⟨hz, _, hxu, hyw⟩ hzt
    obtain ⟨hz0, hφz⟩ := hφ z hz
    obtain ⟨hzt0, hφzt⟩ := hφ (z + t) hzt
    have hsum : φ t + φ z = φ (z + t) := by rw [map_add, add_comm]
    rw [hφt, hφz, hφzt] at hsum
    obtain ⟨c1, c2⟩ := chord M.W ht0 hz0 hzt0 (by convert hsum)
    rw [← hkd, ← hpd, ← hgd] at c1
    have c1' := congrArg M.ι.symm c1
    have c2' := congrArg M.ι.symm c2
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, RingEquiv.symm_apply_apply] at c1' c2'
    rw [← hxu]
    constructor
    · linear_combination M.w z ^ 2 * c1' - M.ι.symm p * M.w z * hyw
    · linear_combination M.w z * c2' - (M.x (z + t) - M.ι.symm s₀) * hyw
  set F : anRing := ⟨_, hFa⟩ with hF
  set G : anRing := ⟨_, hGa⟩ with hG
  set u : anRing := ⟨_, hu⟩ with hu'
  set w : anRing := ⟨_, hw⟩ with hw'
  have E₁ := hatHom_congr M.ι ℓ hℓ ((F - cst (M.ι.symm s₀)) * (u - cst (M.ι.symm s₀) * w) ^ 2)
    (cst (M.ι.symm k) * (u * w) + cst (M.ι.symm p) * w + cst (M.ι.symm g) * w ^ 2)
    (key.mono fun z hz => hz.1)
  have E₂ := hatHom_congr M.ι ℓ hℓ (G * (u - cst (M.ι.symm s₀) * w))
    ((1 + cst (M.ι.symm t₀) * w) * (F - cst (M.ι.symm s₀)) -
      (cst (M.ι.symm t₀) + cst (M.ι.symm M.W.a₁) * F + cst (M.ι.symm M.W.a₃)) * (u - cst (M.ι.symm s₀) * w))
    (key.mono fun z hz => hz.2)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, hatHom_cst] at E₁ E₂
  obtain ⟨r1, r2, r3⟩ := series (U := hatHom M.ι ℓ hℓ u) (V := hatHom M.ι ℓ hℓ w) hv hys hv0 hys0 hU hV
    hs ht h1 h3 hk hp hg E₁ E₂
  refine ⟨r1, r2, fun r hr => ?_⟩
  by_contra hcon
  push Not at hcon
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hcon 1 one_pos)
  have hB : Bd r (hatHom M.ι ℓ hℓ F - C s₀) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : constantCoeff (hatHom M.ι ℓ hℓ F) = M.ι (M.x (0 + t)) :=
        (TaylorRead.hat_laws q M.ι ℓ hℓ).2.2.2.1 _
      simp [this, hs₀, hr0]
    · rw [map_sub, coeff_C, if_neg hm.ne', sub_zero]
      exact hcon m hm
  obtain ⟨b1, b2⟩ := r3 r hB
  have hc : 2 * k + M.W.a₁ * p ∈ intRing q := add_mem (mul_mem (n 2) hk) (mul_mem h1 hp)
  have hA : ‖b ^ 2 * k - 16 * (2 * k + M.W.a₁ * p) ^ 2‖ ≤ 1 :=
    (sub_mem (mul_mem (pow_mem hb _) hk) (mul_mem (n 16) (pow_mem hc _)) : _ ∈ intRing q)
  have hB' : ‖b ^ 2 * (M.W.a₁ * k - a * p) - 8 * M.W.a₁ * (2 * k + M.W.a₁ * p) ^ 2 - 27 * p ^ 3 +
      9 * b * (2 * k + M.W.a₁ * p) * p‖ ≤ 1 :=
    (add_mem (sub_mem (sub_mem (mul_mem (pow_mem hb _) (sub_mem (mul_mem h1 hk) (mul_mem ha hp)))
      (mul_mem (mul_mem (n 8) h1) (pow_mem hc _))) (mul_mem (n 27) (pow_mem hp _)))
      (mul_mem (mul_mem (mul_mem (n 9) hb) hc) hp) : _ ∈ intRing q)
  have : ‖M.W.Δ‖ ≤ r := by
    rw [disc_eq M.W ht0.1 k p a b hkd hpd had hbd]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_right (norm_nonneg _) hA).trans b1
    · exact (mul_le_of_le_one_right (norm_nonneg _) hB').trans b2
  linarith
end GlobalTheory.MomOne.Transl
