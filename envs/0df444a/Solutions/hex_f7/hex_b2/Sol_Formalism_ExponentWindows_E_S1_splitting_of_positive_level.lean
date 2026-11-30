-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.splitting_of_positive_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:59:38.877504+00:00
-- url     : https://prove2.me/submissions/32d1605a-adc8-4082-a773-fd06e7cfeb83

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_0c.hex_7a.Thm_Formalism_ExponentWindows_E_S1_sm_pow_le_X
import Theorems.hex_be.hex_8e.Thm_Formalism_ExponentWindows_E_S1_phiIt_sub
import Theorems.hex_81.hex_ee.Thm_Formalism_ExponentWindows_E_S1_phiIt_neg
import Theorems.hex_2a.hex_e0.Thm_Formalism_ExponentWindows_E_S1_phiIt_lc
import Theorems.hex_5c.hex_e0.Thm_Formalism_ExponentWindows_E_S1_phi_lc_smul
import Theorems.hex_6d.hex_81.Thm_Formalism_ExponentWindows_E_S1_gam_lc_smul
import Theorems.hex_f1.hex_51.Thm_Formalism_ExponentWindows_E_S1_phiIt_comp
import Theorems.hex_89.hex_da.Thm_Formalism_ExponentWindows_E_S1_gam_phiIt
import Theorems.hex_60.hex_99.Thm_Formalism_ExponentWindows_E_S1_phiIt_pull
import Theorems.hex_04.hex_31.Thm_Formalism_ExponentWindows_E_S1_mem_pull
import Theorems.hex_d5.hex_7f.Thm_Formalism_ExponentWindows_E_S1_phiIt_stable
import Theorems.hex_d3.hex_58.Thm_Formalism_ExponentWindows_E_S1_gamR_mem
import Theorems.hex_a4.hex_bd.Thm_Formalism_ExponentWindows_E_S1_hom_phiIt
import Theorems.hex_6f.hex_0e.Thm_Formalism_ExponentWindows_E_S1_hom_pull
import Theorems.hex_43.hex_8a.Thm_Formalism_ExponentWindows_E_S1_Efun_cut
import Theorems.hex_df.hex_0e.Thm_Formalism_ExponentWindows_E_S1_Efun_step
import Theorems.hex_81.hex_ee.Thm_Formalism_ExponentWindows_E_S1_Efun_prev
import Theorems.hex_3b.hex_03.Thm_Formalism_ExponentWindows_E_S1_Efun_gam
import Theorems.hex_ff.hex_ed.Thm_Formalism_ExponentWindows_E_S1_Efun_sub
import Theorems.hex_14.hex_a8.Thm_Formalism_ExponentWindows_E_S1_Efun_hom
import Theorems.hex_25.hex_4a.Thm_Formalism_ExponentWindows_E_S1_Efun_ind
import Theorems.hex_8b.hex_57.Thm_Formalism_ExponentWindows_E_S1_sum_single
import Theorems.hex_b0.hex_9f.Thm_Formalism_ExponentWindows_E_S1_le_dv
import Theorems.hex_30.hex_3f.Thm_P2M_Formalism_ExponentWindows_E_S1_d__sum_b00a3f952488
import Theorems.hex_0a.hex_ed.Thm_P2M_Formalism_ExponentWindows_E_S1_d__sum_7a29b78eb379
import Theorems.hex_e8.hex_f7.Thm_Formalism_ExponentWindows_E_S1_phiIt_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution :
    ∀ (O : Type) [CommRing O] (B : Base O) (n : ℕ) [NeZero n] (Cu : Cuts n)
    (abelian₂ : ZMod n → PowerSeries O) (j M g sig rr : ℕ)
    (V₂ V₀ : Type) [AddCommGroup V₂] [Module (PowerSeries O) V₂] [AddCommGroup V₀]
    [Module (PowerSeries O) V₀] (L₂ : Lat B n V₂) (L₀ : Lat B n V₀) (e₀ : V₀) (Y : Ext L₂ L₀)
    (y₀ z₀ : ZMod n → V₂), 1 ≤ M →
    B.Good j M g → L₂.Good Cu j M g sig → (∀ c ∈ Cu.cuts, j ≤ Cu.ell c) →
    (∀ i, L₀.φ i e₀ = e₀) → (∀ i, L₀.γ i e₀ = e₀) →
    Y.Rep e₀ y₀ z₀ → Y.Good e₀ Cu abelian₂ j M g rr →
    ∃ (w : ZMod n → V₂) (yc zc : ZMod n → ZMod n → V₂),
      (∀ c ∈ Cu.cuts, L₂.Wc Cu abelian₂ c (w c) ∧ L₂.IsRho c j M g sig (w c) (yc c) (zc c)) ∧
      L₂.IsCobound (B.lc ^ (rr + 2 * sig) • y₀ - ∑ c ∈ Cu.cuts, yc c)
        (B.lc ^ (rr + 2 * sig) • z₀ - ∑ c ∈ Cu.cuts, zc c) := by
  intro O _ B n _ Cu abelian₂ j M g sig rr V₂ V₀ _ _ _ _ L₂ L₀ e₀ Y y₀ z₀ hM hB hL hj hφ0 hγ0 hRep hY
  obtain ⟨E₀, hE₀π, hE₀y, hE₀z⟩ := hRep
  obtain ⟨Ya, Yb, Yc, -, -, Yf, Yg⟩ := hY
  obtain ⟨-, h2, h3, -, h5, -, -, -⟩ := id hL
  have πι : ∀ u, Y.π.f (Y.ι.f u) = 0 := fun u => (Y.exact _).2 ⟨u, rfl⟩

  have choice : ∀ c, ∃ (x : Y.VY) (z τ : V₂), Y.ι.f z = Y.LY.γ c x - x ∧ (c ∈ Cu.cuts →
      x ∈ Y.LY.N c ∧ Y.π.f x = B.lc ^ rr • e₀ ∧ z ∈ sm X (L₂.N c) ∧
        L₂.IsTr c j M g sig z τ) := by
    intro c
    by_cases hc : c ∈ Cu.cuts
    · obtain ⟨x, hx, hxπ⟩ := Ya c hc
      have h0 : Y.π.f (Y.LY.γ c x - x) = 0 := by
        rw [map_sub, Y.π.γ_comm, hxπ, gam_lc_smul, hγ0, sub_self]
      obtain ⟨z, hz⟩ := (Y.exact _).1 h0
      have hzN : z ∈ sm X (L₂.N c) := by
        have := Yc c 1 z (by rw [hz, pow_one]; exact Yb c x hx)
        rwa [pow_one] at this
      obtain ⟨τ, hτ⟩ := h5 c hc z hzN
      exact ⟨x, z, τ, hz, fun _ => ⟨hx, hxπ, hzN, hτ⟩⟩
    · exact ⟨0, 0, 0, by simp, fun h => absurd h hc⟩
  choose x z τ hzx hdat using choice
  obtain ⟨R, hR⟩ : ∃ R : ZMod n → Y.VY,
      ∀ c, R c = B.lc ^ sig • Y.LY.phiIt c j (x c) - Y.ι.f (τ c) := ⟨_, fun _ => rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ZMod n → V₂,
      ∀ c, ξ c = B.lc ^ sig • L₂.phiIt c j (z c) - (L₂.γ (c + j) (τ c) - τ c) := ⟨_, fun _ => rfl⟩
  have hιξ : ∀ c, Y.ι.f (ξ c) = Y.LY.γ (c + j) (R c) - R c := by
    intro c
    rw [hR, hξ]
    simp only [map_sub, map_smul, hom_phiIt, hzx, Y.ι.γ_comm, phiIt_sub, gam_lc_smul]
    rw [gam_phiIt Y.LY c _ j rfl]
    simp only [smul_sub]
    abel
  have hξM : ∀ c ∈ Cu.cuts, ξ c ∈ sm (X ^ M) (L₂.N (c + j)) := by
    intro c hc
    rw [hξ]
    exact gamR_mem L₂ hB hL hc (hdat c hc).2.2.1 (hdat c hc).2.2.2
  have hRπ : ∀ c ∈ Cu.cuts, Y.π.f (R c) = B.lc ^ (rr + sig) • e₀ := by
    intro c hc
    rw [hR, map_sub, map_smul, hom_phiIt, (hdat c hc).2.1, πι, sub_zero, phiIt_lc,
      phiIt_fixed L₀ hφ0, smul_smul, ← pow_add, add_comm]

  have hEπ : ∀ i, Y.π.f (Efun Cu Y.LY j R i) = B.lc ^ (rr + sig) • e₀ :=
    Efun_ind Cu Y.LY j R (fun _ v => Y.π.f v = B.lc ^ (rr + sig) • e₀) hRπ
      (fun i v hv => by rw [Y.π.φ_comm, hv, phi_lc_smul, hφ0])
  have hZM : ∀ i, Efun Cu L₂ j ξ i ∈ sm (X ^ M) (L₂.N i) :=
    Efun_ind Cu L₂ j ξ (fun i v => v ∈ sm (X ^ M) (L₂.N i)) hξM (fun i v hv => h2 i v hv)
  have hιZ : ∀ i, Y.ι.f (Efun Cu L₂ j ξ i)
      = Y.LY.γ i (Efun Cu Y.LY j R i) - Efun Cu Y.LY j R i := by
    intro i
    rw [Efun_hom, Efun_gam, ← Efun_sub]
    simp only [hιξ]
  have hm : ∀ i, ∃ m, Y.ι.f m = B.lc ^ (rr + sig) • E₀ i - Efun Cu Y.LY j R i := fun i =>
    (Y.exact _).1 (by rw [map_sub, map_smul, hE₀π, hEπ, sub_self])
  choose m hm using hm

  have hw : ∀ c, ∃ w, c ∈ Cu.cuts → Y.ι.f w
      = Y.LY.phiIt (c - (Cu.ell c : ZMod n) + j) (Cu.ell c - j) (R (c - (Cu.ell c : ZMod n)))
        - B.lc ^ sig • x c := by
    intro c
    by_cases hc : c ∈ Cu.cuts
    · have h0 : Y.π.f (Y.LY.phiIt (c - (Cu.ell c : ZMod n) + j) (Cu.ell c - j)
          (R (c - (Cu.ell c : ZMod n))) - B.lc ^ sig • x c) = 0 := by
        rw [map_sub, hom_phiIt, hRπ _ (Cu.prev_mem c hc), phiIt_lc, phiIt_fixed L₀ hφ0, map_smul,
          (hdat c hc).2.1, smul_smul, ← pow_add, add_comm sig rr, sub_self]
      obtain ⟨w, hw⟩ := (Y.exact _).1 h0
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose w hw using hw
  have idx : ∀ c ∈ Cu.cuts,
      c = c - (Cu.ell c : ZMod n) + j + ((Cu.ell c - j : ℕ) : ZMod n) := by
    intro c hc
    rw [Nat.cast_sub (hj c hc)]; ring
  have hγw : ∀ c ∈ Cu.cuts, L₂.γ c (w c) - w c
      = L₂.phiIt (c - (Cu.ell c : ZMod n) + j) (Cu.ell c - j) (ξ (c - (Cu.ell c : ZMod n)))
        - B.lc ^ sig • z c := by
    intro c hc
    apply Y.ι_inj
    simp only [map_sub, map_smul, Y.ι.γ_comm, hw c hc, hom_phiIt, hιξ, phiIt_sub, hzx,
      gam_lc_smul]
    rw [gam_phiIt Y.LY _ c _ (idx c hc)]
    simp only [smul_sub]
    abel
  have hφξ : ∀ c ∈ Cu.cuts,
      L₂.phiIt (c - (Cu.ell c : ZMod n) + j) (Cu.ell c - j) (ξ (c - (Cu.ell c : ZMod n)))
        ∈ sm (X ^ M) (L₂.N c) := fun c hc =>
    phiIt_stable L₂ h2 _ c _ (idx c hc) (hξM _ (Cu.prev_mem c hc))
  obtain ⟨r, hr⟩ : ∃ r : ZMod n → V₂,
      ∀ c, r c = B.lc ^ sig • L₂.phiIt c j (w c) - (-(B.lc ^ sig • τ c)) := ⟨_, fun _ => rfl⟩
  have hYid : ∀ i, Y.ι.f ((∑ c ∈ Cu.cuts, (Pi.single (c + (j : ZMod n)) (r c) : ZMod n → V₂)) i)
      = B.lc ^ sig • Y.LY.dφ (Efun Cu Y.LY j R) i := by
    intro i
    rw [sum_single]
    by_cases hi : i - (j : ZMod n) ∈ Cu.cuts
    · rw [if_pos hi]
      obtain ⟨c, rfl⟩ : ∃ c, i = c + (j : ZMod n) := ⟨i - j, by ring⟩
      have e : c + (j : ZMod n) - j = c := by ring
      rw [e] at hi ⊢
      have comp : Y.LY.phiIt c j (Y.LY.phiIt (c - (Cu.ell c : ZMod n) + j) (Cu.ell c - j)
          (R (c - (Cu.ell c : ZMod n))))
          = Y.LY.phiIt (c - (Cu.ell c : ZMod n) + j) (Cu.ell c) (R (c - (Cu.ell c : ZMod n))) := by
        rw [phiIt_comp Y.LY _ c _ _ (idx c hi), Nat.sub_add_cancel (hj c hi)]
      unfold Lat.dφ
      rw [Efun_prev Cu Y.LY j R hi, Efun_cut Cu Y.LY j R hi, hr, hR c]
      simp only [map_sub, map_neg, map_smul, hom_phiIt, hw c hi, phiIt_sub, phiIt_lc, comp]
      simp only [smul_sub]
      abel
    · rw [if_neg hi, map_zero]
      unfold Lat.dφ
      rw [← Efun_step Cu Y.LY j R hi, sub_self, smul_zero]
  have hcoc : ∀ i, L₂.dγ (∑ c ∈ Cu.cuts, (Pi.single (c + (j : ZMod n)) (r c) : ZMod n → V₂)) i
      = B.lc ^ sig • L₂.dφ (Efun Cu L₂ j ξ) i := by
    intro i
    apply Y.ι_inj
    unfold Lat.dγ Lat.dφ
    rw [map_sub, Y.ι.γ_comm, hYid, gam_lc_smul, LinearMap.map_smul, map_sub, Y.ι.φ_comm, hιZ, hιZ]
    unfold Lat.dφ
    rw [map_sub, map_sub, Y.LY.comm]
    simp only [smul_sub]
    abel
  have htM : ∀ i, B.lc ^ sig • L₂.dφ (Efun Cu L₂ j ξ) i ∈ sm (X ^ M) (L₂.N i) := fun i =>
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (h2 i _ (hZM (i - 1))) (hZM i))
  have hzc : ∀ c, ∃ zc : ZMod n → V₂, c ∈ Cu.cuts → (∀ i, zc i ∈ sm (X ^ M) (L₂.N i)) ∧
      L₂.dφ zc = L₂.dγ (Pi.single (c + (j : ZMod n)) (r c)) := by
    intro c
    by_cases hc : c ∈ Cu.cuts
    · obtain ⟨zc, hzc, -⟩ := h3 (L₂.dγ (Pi.single (c + (j : ZMod n)) (r c))) (by
        intro i
        by_cases hi : i = c + (j : ZMod n)
        · have := htM i
          rw [← hcoc] at this
          unfold Lat.dγ at this ⊢
          rw [sum_single] at this
          subst hi
          have e : c + (j : ZMod n) - j = c := by ring
          rw [e, if_pos hc] at this
          rwa [Pi.single_eq_same]
        · unfold Lat.dγ
          rw [Pi.single_eq_of_ne hi, map_zero, sub_zero]
          exact Submodule.zero_mem _)
      exact ⟨zc, fun _ => hzc⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose zc hzc using hzc
  have hsum : ∑ c ∈ Cu.cuts, zc c = B.lc ^ sig • Efun Cu L₂ j ξ := by
    apply (h3 _ htM).unique
    · refine ⟨fun i => ?_, ?_⟩
      · rw [Finset.sum_apply]
        exact Submodule.sum_mem _ (fun c hc => (hzc c hc).1 i)
      · rw [dφ_sum, Finset.sum_congr rfl (fun c hc => (hzc c hc).2), ← dγ_sum]
        funext i
        exact hcoc i
    · refine ⟨fun i => Submodule.smul_mem _ _ (hZM i), ?_⟩
      funext i
      simp only [Lat.dφ, Pi.smul_apply, phi_lc_smul, smul_sub]
  have hpow : B.lc ^ (rr + 2 * sig) = B.lc ^ sig * B.lc ^ (rr + sig) := by
    rw [← pow_add]; congr 1; ring
  refine ⟨w, fun c => Pi.single (c + (j : ZMod n)) (r c), zc, ?_, B.lc ^ sig • m, ?_, ?_⟩
  · intro c hc
    obtain ⟨hx, -, hz, hτP, K, v, hv, e1, e2⟩ := hdat c hc
    have hc' := Cu.prev_mem c hc
    refine ⟨⟨?_, ?_⟩, -(B.lc ^ sig • τ c), ⟨?_, K, -(B.lc ^ sig • v), ?_, ?_, ?_⟩, ?_,
      ((hzc c hc).2).symm, (hzc c hc).1⟩
    · unfold Lat.Ic
      rw [hγw c hc]
      exact Submodule.sub_mem _ (sm_pow_le_X hM _ (hφξ c hc)) (Submodule.smul_mem _ _ hz)
    · apply Yg c hc
      rw [hw c hc]
      refine Submodule.sub_mem _ (le_dv _ _ ?_) (Submodule.smul_mem _ _ (Yf c hc hx))
      rw [hR, phiIt_sub, phiIt_lc, phiIt_comp Y.LY _ _ j _ rfl, Nat.add_sub_cancel' (hj c hc)]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (mem_pull Y.LY _ _ (hdat _ hc').1)) ?_
      have := phiIt_pull Y.LY (c - (Cu.ell c : ZMod n)) _ j (Cu.ell c - j) rfl
        (hom_pull Y.ι _ j (hdat _ hc').2.2.2.1)
      rwa [Nat.add_sub_cancel' (hj c hc)] at this
    · exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hτP)
    · exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hv)
    · rw [hγw c hc]
      have e : L₂.γ c (-(B.lc ^ sig • v)) - -(B.lc ^ sig • v) - B.lc ^ K •
          (L₂.phiIt (c - (Cu.ell c : ZMod n) + j) (Cu.ell c - j) (ξ (c - (Cu.ell c : ZMod n)))
            - B.lc ^ sig • z c)
          = -(B.lc ^ sig • ((L₂.γ c v - v) - B.lc ^ K • z c)) - B.lc ^ K •
            L₂.phiIt (c - (Cu.ell c : ZMod n) + j) (Cu.ell c - j)
              (ξ (c - (Cu.ell c : ZMod n))) := by
        rw [map_neg, gam_lc_smul]
        simp only [smul_sub, smul_smul, mul_comm (B.lc ^ K) (B.lc ^ sig)]
        abel
      rw [e]
      exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ e1))
        (Submodule.smul_mem _ _ (hφξ c hc))
    · have e : B.lc ^ K • -(B.lc ^ sig • τ c) - B.lc ^ sig • L₂.phiIt c j (-(B.lc ^ sig • v))
          = -(B.lc ^ sig • (B.lc ^ K • τ c - B.lc ^ sig • L₂.phiIt c j v)) := by
        rw [phiIt_neg, phiIt_lc]
        simp only [smul_sub, smul_neg, smul_smul, mul_comm (B.lc ^ K) (B.lc ^ sig)]
        abel
      rw [e]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ e2)
    · simp only [hr]
  · funext i
    apply Y.ι_inj
    rw [Pi.sub_apply, map_sub, hYid, Pi.smul_apply, map_smul, hE₀y]
    simp only [Lat.dφ, Pi.smul_apply, map_sub, map_smul, Y.ι.φ_comm, hm, phi_lc_smul, hpow,
      smul_sub, smul_smul]
    abel
  · funext i
    apply Y.ι_inj
    rw [hsum, Pi.sub_apply, map_sub, Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, hE₀z, hιZ]
    simp only [Lat.dγ, Pi.smul_apply, map_sub, map_smul, Y.ι.γ_comm, hm, gam_lc_smul, hpow,
      smul_sub, smul_smul]
    abel
end Formalism.ExponentWindows.E.S1
