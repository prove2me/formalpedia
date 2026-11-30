-- Prove2me | solution 1 for Formalism.L2.SG.Pf.G2.disc_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:39:25.657836+00:00
-- url     : https://prove2.me/submissions/dcfeeaf8-55a0-4310-b937-78551f3009e3

import Mathlib
import Definitions.hex_14.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocFLeSpanK
import Definitions.hex_8c.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscEquiv
import Theorems.hex_33.hex_59.Thm_Formalism_L2_SG_Pf_G2_h_phi
import Theorems.hex_0d.hex_1c.Thm_Formalism_L2_SG_Pf_G2_phi_mem
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_43.hex_6f.Thm_Formalism_HermitianLattices_Ext_L3_HU_jK_mem_SP
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_53.hex_c6.Thm_Formalism_L2_SG_Pf_G2_div_mem_SP_iff
import Theorems.hex_07.hex_df.Thm_Formalism_L2_SG_Pf_G2_exists_sub_div_mem_SP
import Theorems.hex_b1.hex_94.Thm_Formalism_L2_SG_Pf_G2_mem_B_iff
import Theorems.hex_25.hex_e1.Thm_Formalism_L2_SG_Pf_G2_mem_locF_dualIn_iff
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.G2
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "jK" => algebraMap (𝓞 K) K
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {X : Submodule K V} {L : Submodule (𝓞 K) V} {𝔭 : Ideal (𝓞 F)}
  {n : ℕ} {b : Fin n → V} {a : Fin n → 𝓞 F}
namespace Formalism.L2.SG.Pf.G2
theorem _root_.solution (hF : IsFixF K F) (h𝔭 : 𝔭.IsMaximal) (hL : IsLatIn X L) (hbX : ∀ i, b i ∈ X)
    (hloc : locF 𝔭 (Submodule.span (𝓞 K) (Set.range b)) = locF 𝔭 L)
    (horth : ∀ i j, i ≠ j → h (b i) (b j) = 0)
    (hdiag : ∀ i, h (b i) (b i) = algebraMap F K ((a i : 𝓞 F) : F)) (ha : ∀ i, a i ≠ 0) :
    Nonempty (DiscMod h X L 𝔭 ≃ₗ[𝓞 K] ∀ i : Fin n, 𝓞 K ⧸ extP K 𝔭 ^ vF 𝔭 (a i)) := by
  classical
  haveI := h𝔭.isPrime
  have hA : ∀ z, phi b a z ∈ locF 𝔭 (dualIn h X L) := fun z =>
    (mem_locF_dualIn_iff hbX hloc horth hdiag ha hF h𝔭 hL _).mpr
      ⟨phi_mem hbX z, fun i => by rw [h_phi horth hdiag ha]; exact HU.jK_mem_SP _⟩
  let ψ₀ : (Fin n → 𝓞 K) →ₗ[𝓞 K] locF 𝔭 (dualIn h X L) := LinearMap.codRestrict _ (phi b a) hA
  let ψ := ((locF 𝔭 L).comap (locF 𝔭 (dualIn h X L)).subtype).mkQ.comp ψ₀
  have hker : LinearMap.ker ψ = Submodule.pi Set.univ (fun i => extP K 𝔭 ^ vF 𝔭 (a i)) := by
    ext z
    simp only [ψ, ψ₀, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.codRestrict_apply, Submodule.mem_pi, Set.mem_univ, forall_const]
    rw [mem_B_iff hbX hloc horth hdiag ha h𝔭.isPrime hL]
    simp only [h_phi horth hdiag ha, div_mem_SP_iff h𝔭 (ha _)]
    exact ⟨fun hz => hz.2, fun hz => ⟨phi_mem hbX z, hz⟩⟩
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ :=
      Submodule.Quotient.mk_surjective ((locF 𝔭 L).comap (locF 𝔭 (dualIn h X L)).subtype) q
    have hx' := (mem_locF_dualIn_iff hbX hloc horth hdiag ha hF h𝔭 hL x).mp hx
    choose z hz using fun i => exists_sub_div_mem_SP h𝔭 (ha i) (hx'.2 i)
    refine ⟨z, ?_⟩
    simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    simp only [ψ₀, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
      LinearMap.codRestrict_apply]
    rw [mem_B_iff hbX hloc horth hdiag ha h𝔭.isPrime hL]
    refine ⟨X.sub_mem (phi_mem hbX z) hx'.1, fun i => ?_⟩
    rw [map_sub, h_phi horth hdiag ha]
    have := Subring.neg_mem _ (hz i)
    rwa [← neg_div, neg_sub] at this
  exact ⟨(LinearMap.quotKerEquivOfSurjective ψ hsurj).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ Submodule.quotientPi _⟩
end Formalism.L2.SG.Pf.G2
