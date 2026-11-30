-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.LIOrb.cnt_tube_refine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:35:17.386653+00:00
-- url     : https://prove2.me/submissions/74ba59b0-2011-4004-bb89-7e5d55cc1e7a

import Definitions.hex_b9.hex_f8.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ApplyMemSmulOfMemAutSub
import Definitions.hex_d1.hex_7b.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardQuotInfNeZero
import Definitions.hex_b8.hex_65.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomCongr
import Definitions.hex_25.hex_97.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLatticeVdLeOne
import Definitions.hex_87.hex_bc.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_IsIntegralAtLocF
import Definitions.hex_02.hex_d0.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MemSmulTopIff
import Theorems.hex_a2.hex_17.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_DA_apply_mem
import Theorems.hex_10.hex_94.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_cnt_congr
import Theorems.hex_01.hex_40.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_pow_smul_anti
import Theorems.hex_a2.hex_7f.Thm_Formalism_HermitianLattices_Ext_L3_exists_exact_near
import Theorems.hex_4b.hex_74.Thm_Formalism_HermitianLattices_Ext_L3_exists_isom_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Filter
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.LIOrb
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
namespace Formalism.HermitianLattices.Ext.L3.LIOrb
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F)
    {h : V →ₗ⋆[K] V →ₗ[K] K} (hs : h.IsSymm) (hd : IsTotPosDef h) {A₀ : Submodule (𝓞 K) V}
    (hA₀ : Submodule.IsLattice K A₀) (hA₀i : Formalism.HermitianLatticesTheory.IsIntegralLat h A₀) {𝔭 : Ideal (𝓞 F)}
    (h𝔭 : 𝔭.IsMaximal) {n : 𝓞 F} (hn : n ≠ 0) {x : V} (hxA : x ∈ locF 𝔭 A₀)
    (hx : h x x = algebraMap F K (n : F))
    {J : ℕ} (hJ : 4 * vF 𝔭 n + eA h (locF 𝔭 A₀) 𝔭 + 1 ≤ J)
    {C : Subgroup (V ≃ₗ[K] V)} (hC : C ≤ autSub h (locF 𝔭 A₀))
    (hΓ : ∀ g ∈ autSub h (locF 𝔭 A₀), (∀ z ∈ locF 𝔭 A₀,
      g z - z ∈ ((extP K 𝔭) ^ (J - 2 * vF 𝔭 n) • locF 𝔭 A₀ : Submodule (𝓞 K) V)) → g ∈ C)
    {B : Submodule (𝓞 K) V} (hBA : B ≤ locF 𝔭 A₀) {r : ℕ}
    (hr : ((extP K 𝔭) ^ r • locF 𝔭 A₀ : Submodule (𝓞 K) V) ≤ B) {J₂ : ℕ} (hJ₂ : J ≤ J₂) :
    ∀ᶠ k in atTop, cnt h (locF 𝔭 A₀) 𝔭 k n (tube C (locF 𝔭 A₀) 𝔭 J x) =
      cnt h (locF 𝔭 A₀) 𝔭 k n (tube C B 𝔭 J₂ x) := by
  set A := locF 𝔭 A₀ with hA
  obtain ⟨c₀, hc₀⟩ := exists_exact_near hK hF hs hd hA₀ hA₀i h𝔭 hn ⟨x, hx⟩
  filter_upwards [eventually_ge_atTop (c₀ + (J₂ + r))] with k hk
  refine cnt_congr h A 𝔭 k n fun y hy hyn => ⟨?_, ?_⟩
  · rintro ⟨c, hc, hyc⟩
    obtain ⟨x', hx'A, hx', hx'y⟩ := hc₀ k (by omega) y hy hyn
    have hcA := hC hc
    have h1 : x' - c x ∈ ((extP K 𝔭) ^ J • A : Submodule (𝓞 K) V) := by
      have := add_mem (pow_smul_anti 𝔭 A (show J ≤ k - c₀ by omega) hx'y) hyc
      rwa [sub_add_sub_cancel] at this
    obtain ⟨γ, hγ1, hγ2, hγ3⟩ := exists_isom_congr hK hF hs hd hA₀ hA₀i h𝔭 hn
      (DA.apply_mem hcA.2 hxA) hx'A (by rw [hcA.1, hx]) hx' hJ h1
    refine ⟨γ * c, mul_mem (hΓ γ hγ1 hγ2) hc, ?_⟩
    rw [LinearEquiv.mul_apply, hγ3, ← neg_sub]
    apply neg_mem
    have h2 := pow_smul_anti 𝔭 A (show J₂ + r ≤ k - c₀ by omega) hx'y
    rw [pow_add, mul_smul] at h2
    exact Submodule.smul_mono le_rfl hr h2
  · rintro ⟨c, hc, hyc⟩
    exact ⟨c, hc, pow_smul_anti 𝔭 A hJ₂ (Submodule.smul_mono le_rfl hBA hyc)⟩
end Formalism.HermitianLattices.Ext.L3.LIOrb
