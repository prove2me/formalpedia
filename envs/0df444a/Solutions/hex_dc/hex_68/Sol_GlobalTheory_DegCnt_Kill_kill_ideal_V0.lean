-- Prove2me | solution 1 for GlobalTheory.DegCnt.Kill.kill_ideal_V0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:30:31.041764+00:00
-- url     : https://prove2.me/submissions/f5b201a6-cce5-493e-8a67-d9abee3a8ad2

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
import Theorems.hex_05.hex_c3.Thm_GlobalTheory_DegCnt_Kill_c_ne
import Theorems.hex_40.hex_16.Thm_GlobalTheory_DegCnt_Kill_Dj_ne
import Theorems.hex_ea.hex_7c.Thm_GlobalTheory_DegCnt_Kill_swap0
import Theorems.hex_34.hex_4a.Thm_P2M_GlobalTheory_DegCnt_Kill_z_e__2b600df13fe6
import Theorems.hex_54.hex_32.Thm_GlobalTheory_DegCnt_Kill_orth_Xa
import Theorems.hex_3c.hex_c1.Thm_GlobalTheory_DegCnt_Kill_iso_Xa
import Theorems.hex_f0.hex_fa.Thm_GlobalTheory_DegCnt_Kill_Xa_le
import Theorems.hex_b5.hex_33.Thm_GlobalTheory_DegCnt_Kill_X_le
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5e.hex_66.Thm_GlobalTheory_DegCnt_FrameCramer_Dl_swap
import Theorems.hex_72.hex_53.Thm_GlobalTheory_DegCnt_FrameCramer_cramer
import Theorems.hex_c1.hex_c6.Thm_GlobalTheory_DegCnt_IdealPow_mem_of_forall
import Theorems.hex_0f.hex_46.Thm_GlobalTheory_UnimodQuot_star_mem_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.Kill
open GlobalTheory.DegCnt.IdealPow GlobalTheory.DegCnt.BlockMinor GlobalTheory.DegCnt.FrameCramer GlobalTheory.DegCnt.Monomial GlobalTheory.UnimodQuot
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.Kill
theorem _root_.solution (N : NF H r) {Λ : Submodule (𝓞 K) V}
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, H.B x y ∈ (1 : Submodule (𝓞 K) K)) (hF : IsFrame N.F Λ N.aa) (hF' : IsFrame N.F' Λ N.aa)
    {𝔠 : Ideal (𝓞 K)} (hT : ∀ x ∈ 𝔠, (N.T : 𝓞 K) ∣ x)
    (hD : ∀ (l : ℕ) (hl : l ≤ r + 1), l ≤ N.j → Dl N.F N.F' l hl ≠ 0 → ∀ x ∈ 𝔠,
      ∀ y ∈ ipow N.𝔡 (2 * ∑ a ∈ Finset.range l, ((r : ℤ) - a)),
        (x : K) * y / Dl N.F N.F' l hl ∈ (1 : Submodule (𝓞 K) K) ∧
        (x : K) * y / star (Dl N.F N.F' l hl) ∈ (1 : Submodule (𝓞 K) K))
    {v : V} (hv : v ∈ V0 N.F N.F') (hvp : ∀ p ∈ Λ, p ∈ V0 N.F N.F' → H.B v p ∈ (1 : Submodule (𝓞 K) K))
    {γ₁ γ₂ γ₃ : 𝓞 K} (h₁ : γ₁ ∈ 𝔠) (h₂ : γ₂ ∈ 𝔠) (h₃ : γ₃ ∈ 𝔠) :
    γ₁ • γ₂ • γ₃ • v ∈ Λ ⊔ rs (𝓞 K) (II N.F N.F') := by
  have hDj := Dj_ne N
  have k1 : ∀ γ ∈ 𝔠, ∀ x ∈ N.F.Xa N.j, (∀ p ∈ Λ, p ∈ N.F'.Xa N.j → H.B x p ∈ (1 : Submodule (𝓞 K) K)) →
      (γ : K) • x ∈ Λ := by
    intro γ hγ x hx hp
    have m := mem_of_forall N.𝔡_ne (neg_add_cancel _) (x := (γ : K) / Dl N.F N.F' N.j _)
      fun y hy => by rw [div_mul_eq_mul_div]; exact (hD N.j _ le_rfl hDj γ hγ y hy).1
    have := (cramer N.F N.F' Λ hint N.𝔡_ne N.𝔡_star hF.1 hF'.1 N.j_le m).2 x hx hp
    rwa [div_mul_cancel₀ _ hDj] at this
  have k2 : ∀ γ ∈ 𝔠, ∀ x ∈ N.F'.Xa N.j, (∀ p ∈ Λ, p ∈ N.F.Xa N.j → H.B x p ∈ (1 : Submodule (𝓞 K) K)) →
      (γ : K) • x ∈ Λ := by
    intro γ hγ x hx hp
    have m := mem_of_forall N.𝔡_ne (neg_add_cancel _) (x := (γ : K) / star (Dl N.F N.F' N.j _))
      fun y hy => by rw [div_mul_eq_mul_div]; exact (hD N.j _ le_rfl hDj γ hγ y hy).2
    have := (cramer N.F' N.F Λ hint N.𝔡_ne N.𝔡_star hF'.1 hF.1 N.j_le m).2 x hx hp
    rwa [Dl_swap N.F N.F', div_mul_cancel₀ _ (star_ne_zero.2 hDj)] at this
  have d1 := X_le N.F N.F' N.j fun a ha => ⟨N.c⁻¹, by
    rw [N.same a.castSucc ha, smul_smul, inv_mul_cancel₀ (c_ne N), one_smul]⟩
  have d2 := X_le N.F' N.F N.j fun a ha => ⟨N.c, N.same a.castSucc ha⟩
  have zX : ∀ {m : ℕ} {x : V}, x ∈ N.F.Xa m → H.B x N.F.z = 0 := fun hx => orth_Xa N.F N.F.zperp hx
  have zX' : ∀ {m : ℕ} {x : V}, x ∈ N.F'.Xa m → H.B x N.F.z = 0 := fun hx =>
    orth_Xa N.F' (fun a => swap0 (z_e' N a)) hx
  have hXV : N.F.X ≤ V0 N.F N.F' := le_sup_left.trans le_sup_left
  have hX'V : N.F'.X ≤ V0 N.F N.F' := le_sup_right.trans le_sup_left
  have hzV : N.F.z ∈ V0 N.F N.F' := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have hzz : H.B N.F.z N.F.z = -(N.T : K) := N.hT ▸ N.F.zz
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨x₀, hx₀, x₀', hx₀', rfl⟩ := Submodule.mem_sup.1 hv₁
  obtain ⟨x, hx, i, hi, hi', rfl⟩ := d1 x₀ hx₀
  obtain ⟨x', hx', i₂, hi₂', hi₂, rfl⟩ := d2 x₀' hx₀'
  obtain ⟨β, rfl⟩ : ∃ β : K, β • N.F.z = v₂ := by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv₂
    refine ⟨a + b * N.c, ?_⟩
    rw [add_smul, mul_smul]
    exact congrArg (fun t => a • N.F.z + b • t) (N.same (Fin.last r) N.j_le).symm
  have hx1 := fun γ hγ => k1 γ hγ x hx fun p hp hp' => by
    have := hvp p hp (hX'V (Xa_le _ _ hp'))
    simpa [iso_Xa N.F' hi' hp', iso_Xa N.F' hx' hp', iso_Xa N.F' hi₂' hp', swap0 (zX' hp')] using this
  have hx2 := fun γ hγ => k2 γ hγ x' hx' fun p hp hp' => by
    have := hvp p hp (hXV (Xa_le _ _ hp'))
    simpa [iso_Xa N.F hi hp', iso_Xa N.F hx hp', iso_Xa N.F hi₂ hp', swap0 (zX hp')] using this
  have h1 : (1 : K) ∈ lead N.F Λ (Fin.last r) := by rw [hF.2]; exact Submodule.mem_one.2 ⟨1, map_one _⟩
  obtain ⟨zt, hzt, ξ₀, hξ₀, hz⟩ := Submodule.mem_sup.1 h1
  obtain ⟨ξ, hξ, ι, hι, hι', rfl⟩ := d1 ξ₀ hξ₀
  have hz' : zt = N.F.z - ξ - ι := by
    have : zt + (ξ + ι) = (1 : K) • N.F.z := hz
    rw [one_smul] at this
    rw [← this]; abel
  have hξp : ∀ p ∈ Λ, p ∈ N.F'.Xa N.j → H.B ξ p ∈ (1 : Submodule (𝓞 K) K) := fun p hp hp' => by
    have := neg_mem (hint zt hzt p hp)
    simpa [hz', iso_Xa N.F' hι' hp', swap0 (zX' hp')] using this
  have hβ : -(β * N.T) - H.B x' ξ ∈ (1 : Submodule (𝓞 K) K) := by
    have := hvp zt hzt (by rw [hz']; exact sub_mem (sub_mem hzV (hXV (Xa_le _ _ hξ))) (hXV hι))
    convert this using 1
    simp [hz', hzz, zX hx, zX hi, zX hi₂, zX' hx', iso_Xa N.F hx hξ, iso_Xa N.F hi hξ, iso_Xa N.F hi₂ hξ,
      iso_Xa N.F hx hι, iso_Xa N.F hi hι, iso_Xa N.F hi₂ hι, iso_Xa N.F' hx' hι', swap0 (zX hξ), swap0 (zX hι)]
    ring
  have hβ2 : (γ₁ : K) * H.B x' ξ ∈ (1 : Submodule (𝓞 K) K) := by
    have := star_mem_one (hξp _ (hx2 γ₁ h₁) (Submodule.smul_mem _ _ hx'))
    rwa [H.herm, H.B.map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  obtain ⟨δ, hδ⟩ := hT γ₂ h₂
  obtain ⟨o₁, ho₁⟩ := Submodule.mem_one.1 hβ
  obtain ⟨o₂, ho₂⟩ := Submodule.mem_one.1 hβ2
  have ho : (γ₁ : K) * γ₂ * β = algebraMap (𝓞 K) K (-(δ * (γ₁ * o₁ + o₂))) := by
    rw [map_neg, map_mul, map_add, map_mul, ho₁, ho₂, hδ]
    show (γ₁ : K) * algebraMap (𝓞 K) K _ * β = -((δ : K) * ((γ₁ : K) * _ + _))
    rw [map_mul, map_natCast]
    show (γ₁ : K) * (_ * (δ : K)) * β = _
    ring
  set M := Λ ⊔ rs (𝓞 K) (II N.F N.F')
  have hI : ∀ {y : V}, y ∈ N.F.X → y ∈ N.F'.X → y ∈ M := fun h h' => Submodule.mem_sup_right ⟨h, h'⟩
  have hL : ∀ {y : V}, (γ₃ : K) • y ∈ Λ → γ₃ • y ∈ M := fun h =>
    Submodule.mem_sup_left (by rw [← algebraMap_smul K γ₃]; exact h)
  have hz3 : γ₃ • N.F.z ∈ M := by
    have : N.F.z = zt + ξ + ι := by rw [hz']; abel
    rw [this, smul_add, smul_add]
    exact add_mem (add_mem (M.smul_mem _ (Submodule.mem_sup_left hzt)) (hL (k1 γ₃ h₃ ξ hξ hξp)))
      (M.smul_mem _ (hI hι hι'))
  rw [smul_add γ₃, smul_add γ₂, smul_add γ₁]
  refine add_mem (M.smul_mem _ (M.smul_mem _ ?_)) ?_
  · rw [smul_add, smul_add, smul_add]
    exact add_mem (add_mem (hL (hx1 γ₃ h₃)) (M.smul_mem _ (hI hi hi')))
      (add_mem (hL (hx2 γ₃ h₃)) (M.smul_mem _ (hI hi₂ hi₂')))
  · have := M.smul_mem (-(δ * (γ₁ * o₁ + o₂))) hz3
    convert this using 1
    rw [← algebraMap_smul K (-(δ * (γ₁ * o₁ + o₂))), ← ho, ← algebraMap_smul K γ₁, ← algebraMap_smul K γ₂,
      smul_comm γ₃ β, smul_smul, smul_smul]
end GlobalTheory.DegCnt.Kill
