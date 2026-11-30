-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.Vac.vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:48:32.616518+00:00
-- url     : https://prove2.me/submissions/5a54caf6-cdc0-4792-b54b-f875a95bb400

import Mathlib
import Definitions.hex_ee.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BanachHol
import Definitions.hex_58.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacCore
import Theorems.hex_27.hex_ff.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_lam_limit
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Vac
variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] (hDS : DslopeFam) (Γ : Subgroup G)
  (Λ : Set ((G → ℂ) → ℂ)) (T : (G → ℂ) → G → ℂ) (I1 : G → ℂ) (s₀ : ℂ) (B : Set ℂ) (hB : IsOpen B) (hs : s₀ ∈ B)
  (E : ℂ → G → ℂ) (cz : ℂ → ℂ) (k₀ : ℕ) (d1 : ℂ → ℂ)
include hB hs
namespace PositivityTheory.Rg.Sw.AbsSt.Vac
theorem _root_.solution {j : ℕ} (hj : j < k₀) (hP : PJ Γ T s₀ B E cz j) (hd1 : ContinuousAt d1 s₀) (hcz0 : cz 0 ≠ 0)
    (hΛlin : ∀ l ∈ Λ, ∀ (a : ℂ) (F F' : G → ℂ), Continuous F → Continuous F' → (∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) →
      (∀ γ ∈ Γ, ∀ g, F' (γ * g) = F' g) → l (a • F + F') = a * l F + l F')
    (hΛcont : ∀ l ∈ Λ, ∀ F : ℂ → G → ℂ, ContinuousOn (fun y : ℂ × G => F y.1 y.2) (B ×ˢ univ) →
      (∀ g, DifferentiableOn ℂ (F · g) B) → (∀ z ∈ B, ∀ γ ∈ Γ, ∀ g, F z (γ * g) = F z g) → ContinuousAt (fun z => l (F z)) s₀)
    (hΛloc : ∀ l ∈ Λ, ∃ H : ℂ → ℂ, ContinuousAt H s₀ ∧ H s₀ = l I1 ∧
      ∀ᶠ z in 𝓝[≠] s₀, l (E z) = (z - s₀) ^ k₀ * d1 z * H z)
    (hTsing : ∀ F, Continuous F → (∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) → (∀ l ∈ Λ, l F = 0) → ∀ g, T F g = 0) :
    ∀ g, ehat E s₀ j s₀ g = 0 := by
  have hFc : Continuous (ehat E s₀ j s₀) :=
    hP.1.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hs, trivial⟩)
  have hFi := hP.2.2.2.1 s₀ hs
  have hl : ∀ l ∈ Λ, l (ehat E s₀ j s₀) = 0 := by
    intro l hl
    rw [lam_limit Γ T I1 s₀ B hB hs E cz k₀ d1 hj.le hP l (hΛlin l hl)
      (hΛcont l hl _ hP.1 hP.2.1 hP.2.2.2.1) hd1 (hΛloc l hl), zero_pow (Nat.sub_ne_zero_of_lt hj),
      zero_mul, zero_mul]
  intro g
  have h1 := hTsing _ hFc hFi hl g
  have h2 := hP.2.2.2.2 s₀ hs g
  rw [h1, sub_self] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left hcz0
end PositivityTheory.Rg.Sw.AbsSt.Vac
