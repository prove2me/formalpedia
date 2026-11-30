-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TemperedBoundGL3.exactAt_locRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:19:15.482043+00:00
-- url     : https://prove2.me/submissions/57d2ae86-39dc-439d-b98d-66196def65c5

import Mathlib
import Definitions.hex_be.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SplitAtOf
import Definitions.hex_00.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DivMemLocRingOfVFEq
import Definitions.hex_2b.hex_11.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsNearRepresentation
import Definitions.hex_f3.hex_ec.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InLZeroIff
import Definitions.hex_b8.hex_ab.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsFracOfFixed
import Definitions.hex_ae.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsNearOfSmul
import Theorems.hex_17.hex_92.Thm_Formalism_L2_SG_Pf_TemperedBoundGL3_exists_F_mul_int
import Theorems.hex_cb.hex_04.Thm_Formalism_L2_SG_Pf_TemperedBoundGL3_exists_near_of_smul
import Theorems.hex_25.hex_40.Thm_Formalism_L2_SG_Pf_TemperedBoundGL3_isIntegral_span
import Theorems.hex_24.hex_c3.Thm_Formalism_L2_SG_Pf_TemperedBoundGL3_notMem_zero
import Theorems.hex_63.hex_1c.Thm_Formalism_FN_unit_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_77.hex_69.Thm_Formalism_HermitianLattices_Ext_L3_BallB_algebraMap_conjO
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_b5.hex_35.Thm_Formalism_HermitianLattices_Ext_L3_HU_pow_mem
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_bd.Thm_Formalism_HermitianLattices_Ext_L3_U0_div_mem_locRing
import Theorems.hex_25.hex_31.Thm_Formalism_HermitianLattices_Ext_L3_U0_exists_frac_of_fixed
import Theorems.hex_92.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_U0_mem_hcompl_of_notMem
import Theorems.hex_8f.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_U0_unit_inv
import Theorems.hex_af.hex_03.Thm_Formalism_HermitianLattices_Ext_L3_U0_unit_mul
import Theorems.hex_4c.hex_39.Thm_Formalism_HermitianLattices_Ext_L3_WA_algebraMap_conjO
import Theorems.hex_c0.hex_5c.Thm_Formalism_HermitianLattices_Ext_L3_WA_isUnitIn_div_iff
import Theorems.hex_de.hex_6f.Thm_Formalism_HermitianLattices_Ext_L3_WA_mem_hcompl_iff
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_c8.hex_d8.Thm_Formalism_L2_SG_Pf_TemperedBoundGL3_exists_norm_congr_pow
import Theorems.hex_fb.hex_5a.Thm_Formalism_L2_SG_Pf_TemperedBoundGL3_h_smul_smul
import Theorems.hex_d4.hex_61.Thm_P2M_Formalism_HermitianLattices_Ext_L3_WCA____ne_zero_cf941fa073ca
import Theorems.hex_a5.hex_66.Thm_P2M_Formalism_HermitianLattices_Ext_L3_localizedQuotients_star___0cafaf6bb2bd
import Theorems.hex_1e.hex_69.Thm_P2M_Formalism_L2_SG_Pf_TemperedBoundGL3____ne_zero_0231ee1bf980
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero



set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TemperedBoundGL3
open Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.U0 Formalism.HermitianLattices.Ext.L3.WA Formalism.HermitianLattices.Ext.L3.WCA Formalism.HermitianLattices.Ext.L3.Cell
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "κ" => algebraMap (𝓞 K) K
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.SG.Pf.TemperedBoundGL3
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) {h : V →ₗ⋆[K] V →ₗ[K] K}
    (hs : h.IsSymm) {P : Ideal (𝓞 K)} (hP : P.IsMaximal) {π : K} (hπ : IsUnif (locRing P) π) :
    G3.ExactAt (locRing P) π h := by
  intro J _ _ b e i₀ ho hu hmin ξ hξ hξu
  have hPp := hP.isPrime
  set 𝔭 := P.comap ι with h𝔭def
  have h𝔭 : 𝔭.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  have hp : 𝔭.IsPrime := h𝔭.isPrime
  have hπS : ∀ m : ℕ, π ^ m ∈ locRing P := fun m => (locRing P).pow_mem hπ.mem m
  have hnormS : ∀ (v : V) (m : ℕ), IsUnitIn (locRing P) (h v v * (π ^ m)⁻¹) →
      h v v ∈ locRing P ∧ h v v ≠ 0 := by
    intro v m hv
    have hπm : π ^ m ≠ 0 := pow_ne_zero _ hπ.ne
    refine ⟨?_, ?_⟩
    · have e1 : h v v = h v v * (π ^ m)⁻¹ * π ^ m := by field_simp
      rw [e1]
      exact (locRing P).mul_mem hv.2.1 (hπS m)
    · intro h0
      apply hv.1
      rw [h0, zero_mul]
  have hfix : ∀ v : V, star (h v v) = h v v := fun v => hs.eq v v
  have hfrac : ∀ (v : V) (m : ℕ), IsUnitIn (locRing P) (h v v * (π ^ m)⁻¹) →
      ∃ f d : 𝓞 F, d ∉ 𝔭 ∧ h v v = κ (ι f) / κ (ι d) := by
    intro v m hv
    obtain ⟨t, s, hs', he⟩ := U0.exists_frac_of_fixed hF hPp (hnormS v m hv).1 (hfix v)
    exact ⟨t, s, hs', he⟩
  choose f d hd hfd using fun i => hfrac (b i) (e i) (hu i)
  obtain ⟨n₁, d₀, hd₀, hξn⟩ := hfrac ξ (e i₀) hξu
  have hB0 := (hnormS _ _ (hu i₀)).2
  have hr : IsUnitIn (locRing P) (h ξ ξ / h (b i₀) (b i₀)) := by
    have hπm : π ^ e i₀ ≠ 0 := pow_ne_zero _ hπ.ne
    have e1 : h ξ ξ / h (b i₀) (b i₀) =
        (h ξ ξ * (π ^ e i₀)⁻¹) * (h (b i₀) (b i₀) * (π ^ e i₀)⁻¹)⁻¹ := by
      field_simp
    rw [e1]
    exact unit_mul hξu (unit_inv (hu i₀))
  obtain ⟨c, s, hs₀, hcs⟩ := U0.exists_frac_of_fixed hF hPp hr.2.1
    (by rw [star_div₀, hfix, hfix])
  have hc₀ : c ∉ 𝔭 := by
    intro hc
    have hu' := hr
    rw [hcs] at hu'
    have h1 := (WA.isUnitIn_div_iff hPp (ι c) (U0.mem_hcompl_of_notMem hF hPp hs₀)).1 hu'
    exact ((WA.mem_hcompl_iff hPp _).1 h1).1 hc
  have hcs𝔭 : c * s ∉ 𝔭 := fun hm => (hp.mem_or_mem hm).elim hc₀ hs₀
  have hD0 : κ (ι d₀) ≠ 0 := κι_ne_zero (notMem_zero hd₀)
  have hS0 : κ (ι s) ≠ 0 := κι_ne_zero (notMem_zero hs₀)
  have hE0 : κ (ι (d i₀)) ≠ 0 := κι_ne_zero (notMem_zero (hd i₀))

  let bb : J → V := fun i => κ (ι (d i)) • b i
  let A : Submodule (𝓞 K) V := Submodule.span (𝓞 K) (Set.range bb)
  have hA : Formalism.HermitianLatticesTheory.IsIntegralLat h A := by
    refine isIntegral_span bb fun i j => ?_
    by_cases hij : i = j
    · subst hij
      refine Submodule.mem_one.2 ⟨ι (d i * f i), ?_⟩
      show κ (ι (d i * f i)) = h (κ (ι (d i)) • b i) (κ (ι (d i)) • b i)
      have hdi : κ (ι (d i)) ≠ 0 := κι_ne_zero (notMem_zero (hd i))
      rw [h_smul_smul, hfd i, localizedQuotients.star_ι hF]
      simp only [map_mul]
      field_simp
    · show h (κ (ι (d i)) • b i) (κ (ι (d j)) • b j) ∈ _
      rw [h_smul_smul, ho i j hij, mul_zero]
      exact Submodule.zero_mem _
  have hmemS : ∀ y, InL 𝔭 A 0 y → y ∈ G3.spanS (locRing P) b := by
    rintro y ⟨t, ht, hty⟩
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hty
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 K)).1 hty
    have ht0 : κ (ι t) ≠ 0 := κι_ne_zero (notMem_zero ht)
    refine ⟨fun i => κ (g i * ι (d i)) / κ (ι t),
      fun i => U0.div_mem_locRing hPp _ (U0.mem_hcompl_of_notMem hF hPp ht), ?_⟩
    have e1 : y = (κ (ι t))⁻¹ • (ι t • y) := by
      rw [← algebraMap_smul K (ι t) y, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    rw [e1, ← hg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [bb]
    rw [← algebraMap_smul K (g i), smul_smul, smul_smul, map_mul]
    congr 1
    ring

  obtain ⟨β, hβ⟩ : ∃ β : V, β = κ (ι d₀) • ξ := ⟨_, rfl⟩
  have hn₁ : n₁ ≠ 0 := by
    rintro rfl
    apply (hnormS ξ _ hξu).2
    rw [hξn]
    simp
  have hβn : h β β = κ (ι (d₀ * n₁)) := by
    rw [hβ, h_smul_smul, hξn, localizedQuotients.star_ι hF]
    simp only [map_mul]
    field_simp
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hξ
  choose sj hsj0 rj hrj using fun j => exists_F_mul_int (K := K) hF (κ (ι d₀) * γ j / κ (ι (d j)))
  have hs'0 : (∏ j, sj j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hsj0 j
  have hs'β : ι (∏ j, sj j) • β ∈ A := by
    have e : ι (∏ j, sj j) • β = ∑ j, (ι (∏ k ∈ Finset.univ.erase j, sj k) * rj j) • bb j := by
      rw [← algebraMap_smul K (ι (∏ j, sj j)) β, hβ, ← hγ, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← algebraMap_smul K (ι (∏ k ∈ Finset.univ.erase j, sj k) * rj j) (bb j)]
      simp only [bb, smul_smul]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ sj (Finset.mem_univ j)]
      have hdj : κ (ι (d j)) ≠ 0 := κι_ne_zero (notMem_zero (hd j))
      have h1 := hrj j
      simp only [map_mul] at h1 ⊢
      rw [← h1]
      field_simp
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨v, hv⟩ := exists_near_of_smul h𝔭 hF hs hA
    (mul_ne_zero (notMem_zero hd₀) hn₁) hβn hs'0 hs'β

  obtain ⟨α, hα⟩ := exists_norm_congr_pow hK hF h𝔭 hcs𝔭 (show 1 ≤ v + 1 by omega)
  obtain ⟨x, hx⟩ : ∃ x : V, x = (κ (ι d₀) * κ α / κ (ι s)) • b i₀ := ⟨_, rfl⟩
  have hxL : InL 𝔭 A 0 x := by
    refine ⟨s * d i₀, fun hm => (hp.mem_or_mem hm).elim hs₀ (hd i₀), ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    have e : ι (s * d i₀) • x = (ι d₀ * α) • bb i₀ := by
      rw [← algebraMap_smul K (ι (s * d i₀)) x, ← algebraMap_smul K (ι d₀ * α) (bb i₀), hx]
      simp only [bb, smul_smul, map_mul]
      congr 1
      field_simp
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₀, rfl⟩)
  have hF0 : κ (ι (f i₀)) = h (b i₀) (b i₀) * κ (ι (d i₀)) := by
    rw [hfd i₀]
    field_simp
  have hN1 : κ (ι n₁) = κ (ι d₀) * (κ (ι c) / κ (ι s) * h (b i₀) (b i₀)) := by
    have e2 : h ξ ξ = κ (ι c) / κ (ι s) * h (b i₀) (b i₀) := by
      have e3 := hcs
      unfold toK at e3
      rw [← e3]
      field_simp
    rw [← e2, hξn]
    field_simp
  have hε : InI 𝔭 (v + 1) (h x x - κ (ι (d₀ * n₁))) := by
    refine ⟨s * s * d i₀, fun hm => (hp.mem_or_mem hm).elim
        (fun hm' => (hp.mem_or_mem hm').elim hs₀ hs₀) (hd i₀),
      ι (d₀ * d₀ * f i₀) * (conjO K α * α - ι (c * s)), Ideal.mul_mem_left _ _ hα, ?_⟩
    rw [hx, h_smul_smul]
    simp only [map_mul, map_sub, WA.algebraMap_conjO, star_mul', star_div₀, localizedQuotients.star_ι hF, hF0, hN1]
    field_simp
  obtain ⟨y, hyL, hyy, -⟩ := hv 1 le_rfl x hxL hε
  obtain ⟨g, hg, rfl⟩ := hmemS y hyL
  have hinv : (κ (ι d₀))⁻¹ ∈ locRing P := by
    have := U0.div_mem_locRing hPp 1 (U0.mem_hcompl_of_notMem hF hPp hd₀)
    rwa [map_one, one_div] at this
  refine ⟨(κ (ι d₀))⁻¹ • ∑ i, g i • b i, ⟨fun i => (κ (ι d₀))⁻¹ * g i,
    fun i => (locRing P).mul_mem hinv (hg i), by rw [Finset.smul_sum]; simp only [smul_smul]⟩, ?_⟩
  rw [h_smul_smul, hyy, hξn, star_inv₀, localizedQuotients.star_ι hF]
  simp only [map_mul]
  field_simp
end Formalism.L2.SG.Pf.TemperedBoundGL3
