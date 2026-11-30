-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.casimir_eq_casVal_of_no
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:33.479133+00:00
-- url     : https://prove2.me/submissions/7c1addb2-16b9-4313-b301-e8217ed4688f

import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_fa.hex_78.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARKinv
import Definitions.hex_64.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrime
import Theorems.hex_69.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_diagE_eT
import Theorems.hex_10.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_casimir_eT
import Theorems.hex_5c.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_cfp_map_sub_smul_one
import Theorems.hex_d4.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_rng_lTensor
import Theorems.hex_f7.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_rng_map
import Theorems.hex_68.hex_0f.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_dOp__comm_diagE_7f96b23c099e
import Theorems.hex_28.hex_68.Thm_ReciprocityTheory_ChartRestriction_DS_casimirK_khwVec_compact
import Theorems.hex_4e.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_casimir_comm
import Theorems.hex_ca.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_cpT_cmT_isCAR
import Theorems.hex_0d.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_dOp_comm_diagE
import Theorems.hex_34.hex_10.Thm_ReciprocityTheory_ChartRestriction_DS_diagE_compact
import Theorems.hex_f6.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_eT_commutesCAR
import Theorems.hex_14.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_eT_isGlRep
import Theorems.hex_c4.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_khw_real_identity
import Theorems.hex_3c.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_lowFock_exists
import Theorems.hex_be.hex_a8.Thm_ReciprocityTheory_ChartRestriction_DS_mem_layer_one
import Theorems.hex_13.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_tens_ker_nontrivial
import Theorems.hex_68.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_tens_khw_vanish
import Theorems.hex_26.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_two_D_sq
import Theorems.hex_21.hex_7f.Thm_ReciprocityTheory_ChartRestriction_DS_zPlus_V
import Theorems.hex_4c.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_zPlus_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hmono : StrictAnti lam)
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
    (hE : IsGlRep E) (hU : IsInfUnitary ε E) {V : Submodule ℂ M}
    (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hNo : ∀ a b : Fin n, a < b → ε a ≠ ε b → ∀ w ∈ layer ε E V 1,
      IsKHWVec ε E (lowK ε lam - root a b) w → w = 0) :
    ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v := by
  obtain ⟨x, hx, -, hx0, hxK⟩ := lowFock_exists ε hE hmono hV
  have hxr : x ∈ LinearMap.range
      (TensorProduct.map V.subtype (LinearMap.id : Fock n →ₗ[ℂ] Fock n)) := hx
  have key : ∀ (a i : Fin n) (s : ℂ),
      ((if ε a = true then (1 : ℂ) else 0) - (if ε i = true then (1 : ℂ) else 0)) = s →
      ε a ≠ ε i → ∀ v ∈ V, E a i v ∈ layer ε E V 1 ⊓
        LinearMap.ker (zPlus ε E - ((∑ c ∈ plusIdx ε, ((lowK ε lam c : ℝ) : ℂ)) + s) • 1) := by
    intro a i s hs hne v hv
    refine Submodule.mem_inf.mpr ⟨mem_layer_one hv hne, ?_⟩
    rw [LinearMap.mem_ker]
    have h1 := LinearMap.congr_fun (zPlus_comm (ε := ε) hE a i) v
    rw [hs] at h1
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at h1
    rw [zPlus_V hE hV v hv, map_smul] at h1
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, h1, add_smul]
    abel
  have hKHW : ∀ D : Module.End ℂ (TensorProduct ℂ M (Fock n)),
      (∀ a b, ε a = ε b → D * diagE ε (eT E) cpT cmT a b = diagE ε (eT E) cpT cmT a b * D) →
      IsKHWVec ε (fun a b => (TensorProduct.map (E a b) LinearMap.id +
        LinearMap.lTensor M (sgE ε cpFock cmFock a b) : Module.End ℂ (TensorProduct ℂ M (Fock n))))
        (lam - rhoC ε + rhoHol ε) (D x) := by
    intro D hD
    have h : IsKHWVec ε (diagE ε (eT E) cpT cmT) (lam - rhoC ε + rhoHol ε) (D x) := by
      refine ⟨fun a => ?_, fun a b hab he => ?_⟩
      · have e := LinearMap.congr_fun (hD a a rfl) x
        simp only [Module.End.mul_apply] at e
        rw [← e, hxK.1 a, map_smul]
      · have e := LinearMap.congr_fun (hD a b he) x
        simp only [Module.End.mul_apply] at e
        rw [← e, hxK.2 a b hab he, map_zero]
    have e := diagE_eT (M := M) (n := n) ε E
    rw [e] at h
    exact h
  have hp : dOp ε (eT E) cpT x = 0 := by
    apply tens_khw_vanish hmono hE hU hV hNo
      (t := (∑ c ∈ plusIdx ε, ((lowK ε lam c : ℝ) : ℂ)) + (-1))
    · intro h
      have : (-1 : ℂ) = 0 := by linear_combination h
      norm_num at this
    · simp only [dOp, LinearMap.sum_apply, Module.End.mul_apply]
      refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun a ha => ?_
      have hi' : ε i = true := (Finset.mem_filter.mp hi).2
      have ha' : ε a = false := (Finset.mem_filter.mp ha).2
      exact rng_map (E a i) (key a i (-1) (by simp [hi', ha']) (by simp [hi', ha']))
        (rng_lTensor (cpFock i a) hxr)
    · exact hKHW _ fun a b hab =>
        dOp_comm_diagE (eT_isGlRep hE) cpT_cmT_isCAR (eT_commutesCAR E) ε a b hab
  have hm : dOp' ε (eT E) cmT x = 0 := by
    apply tens_khw_vanish hmono hE hU hV hNo
      (t := (∑ c ∈ plusIdx ε, ((lowK ε lam c : ℝ) : ℂ)) + 1)
    · intro h
      have : (1 : ℂ) = 0 := by linear_combination h
      norm_num at this
    · simp only [dOp', LinearMap.neg_apply, LinearMap.sum_apply, Module.End.mul_apply]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun a ha => ?_)
      have hi' : ε i = true := (Finset.mem_filter.mp hi).2
      have ha' : ε a = false := (Finset.mem_filter.mp ha).2
      exact rng_map (E i a) (key i a 1 (by simp [hi', ha']) (by simp [hi', ha']))
        (rng_lTensor (cmFock i a) hxr)
    · exact hKHW _ fun a b hab =>
        dOp'_comm_diagE (eT_isGlRep hE) cpT_cmT_isCAR (eT_commutesCAR E) ε a b hab
  have hL : ((2 : ℂ) • ((dOp ε (eT E) cpT + dOp' ε (eT E) cmT) *
      (dOp ε (eT E) cpT + dOp' ε (eT E) cmT))) x = 0 := by
    simp only [LinearMap.smul_apply, Module.End.mul_apply, LinearMap.add_apply, hp, hm, add_zero,
      map_zero, smul_zero]
  rw [two_D_sq (eT_isGlRep hE) cpT_cmT_isCAR (eT_commutesCAR E) ε] at hL
  have hK := casimirK_khwVec_compact ε (fun a b h =>
    diagE_compact (eT_isGlRep hE) cpT_cmT_isCAR (eT_commutesCAR E) ε a b h) hxK
  have hS : (∑ a, ((rhoHol ε a : ℝ) : ℂ) • diagE ε (eT E) cpT cmT a a) x =
      ((dot (rhoHol ε) (lam - rhoC ε + rhoHol ε) : ℝ) : ℂ) • x := by
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, hxK.1, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    simp [dot]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply] at hL
  rw [hK, hS] at hL
  have hr : nsq (lam - rhoC ε + rhoHol ε + rhoC ε) - nsq (rhoC ε) -
      2 * dot (rhoHol ε) (lam - rhoC ε + rhoHol ε) = casVal lam := by
    have := khw_real_identity ε (lam - rhoC ε)
    rw [sub_add_cancel] at this
    rw [casVal]
    exact this
  have hC : casimir (eT E) x = ((casVal lam : ℝ) : ℂ) • x := by
    have h2 : casimir (eT E) x =
        ((nsq (lam - rhoC ε + rhoHol ε + rhoC ε) - nsq (rhoC ε) : ℝ) : ℂ) • x -
          (2 : ℂ) • (((dot (rhoHol ε) (lam - rhoC ε + rhoHol ε) : ℝ) : ℂ) • x) := by
      apply eq_of_sub_eq_zero
      rw [← neg_eq_zero, ← hL]
      abel
    rw [h2, ← hr]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, sub_smul, mul_smul]
  rw [casimir_eT] at hC
  have hTw : ∀ w : M, (casimir E - ((casVal lam : ℝ) : ℂ) • 1) w =
      casimir E w - ((casVal lam : ℝ) : ℂ) • w := fun w => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  have hTx : TensorProduct.map (casimir E - ((casVal lam : ℝ) : ℂ) • 1)
      (LinearMap.id : Fock n →ₗ[ℂ] Fock n) x = 0 := by
    rw [cfp_map_sub_smul_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hC,
      sub_self]
  obtain ⟨v₀, hv₀V, hv₀0, hTv₀⟩ := tens_ker_nontrivial _ hxr hx0 hTx
  have hstab : IsKStableSub ε E (V ⊓ LinearMap.ker (casimir E - ((casVal lam : ℝ) : ℂ) • 1)) := by
    intro a b hab w hw
    obtain ⟨hwV, hwK⟩ := Submodule.mem_inf.mp hw
    rw [LinearMap.mem_ker, hTw, sub_eq_zero] at hwK
    refine Submodule.mem_inf.mpr ⟨hV.2.1 a b hab w hwV, ?_⟩
    rw [LinearMap.mem_ker, hTw]
    have hc := LinearMap.congr_fun (casimir_comm hE a b) w
    simp only [Module.End.mul_apply] at hc
    rw [hc, hwK, map_smul, sub_self]
  rcases hV.2.2.1 _ inf_le_left hstab with h | h
  · exfalso
    have hmem : v₀ ∈ V ⊓ LinearMap.ker (casimir E - ((casVal lam : ℝ) : ℂ) • 1) :=
      Submodule.mem_inf.mpr ⟨hv₀V, hTv₀⟩
    rw [h] at hmem
    exact hv₀0 ((Submodule.mem_bot ℂ).mp hmem)
  · intro v hv
    have hmem : v ∈ V ⊓ LinearMap.ker (casimir E - ((casVal lam : ℝ) : ℂ) • 1) := by
      rw [h]
      exact hv
    have hk := (Submodule.mem_inf.mp hmem).2
    rw [LinearMap.mem_ker, hTw] at hk
    exact sub_eq_zero.mp hk
end ReciprocityTheory.ChartRestriction.DS
