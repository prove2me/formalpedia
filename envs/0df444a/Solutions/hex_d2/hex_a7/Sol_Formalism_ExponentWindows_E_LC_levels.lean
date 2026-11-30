-- Prove2me | solution 1 for Formalism.ExponentWindows.E.LC.levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:59:20.154145+00:00
-- url     : https://prove2.me/submissions/1a2e6bb4-84bd-4118-97bd-4942f6917e21

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Theorems.hex_61.hex_ac.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_lc_pow
import Theorems.hex_61.hex_c3.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_le_dv
import Theorems.hex_c4.hex_9e.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_mem_dv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.LC
open PowerSeries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V₁ V₂ : Type} [AddCommGroup V₁]
  [Module (PowerSeries O) V₁] [AddCommGroup V₂] [Module (PowerSeries O) V₂]
  {L₁ : Lat B n V₁} {L₂ : Lat B n V₂} {h : LatHom L₁ L₂} {c : ZMod n} {ell : ℕ}
  {Λ : PowerSeries O} {r₁ r₂ : ℕ} {S₁ : LevelData L₁ c ell Λ r₁} {S₂ : LevelData L₂ c ell Λ r₂}
namespace Formalism.ExponentWindows.E.LC
theorem _root_.solution (m : LevelMap h S₁ S₂) (ϖ : O) (H b : ℕ → ℕ) (kind : ℕ → Kind)
    (U₁ : ℕ → Submodule O (Fin r₁ → O)) (U₂ : ℕ → Submodule O (Fin r₂ → O)) (g sig rr : ℕ)
    (hRD₁ : S₁.RD g) (hRD₂ : S₂.RD g) (hPa₁ : S₁.Partner sig) (hPa₂ : S₂.Partner sig)
    (hP3₁ : S₁.P3) (hP3₂ : S₂.P3) (hP4a₁ : S₁.DivisibleIff g) (hP4a₂ : S₂.DivisibleIff g)
    (hBr₁ : S₁.Bridge ϖ H b kind U₁) (hBr₂ : S₂.Bridge ϖ H b kind U₂) (hFl : S₂.FlReg ϖ H)
    (hMap : m.MapFl) (hP4d : h.LiftsDivisible c ell g rr)
    (y₂ : Fin r₂ → PowerSeries O) (hy₂ : NN ϖ B.p H b kind U₂ ell y₂) :
    ∃ y₁ : Fin r₁ → PowerSeries O, NN ϖ B.p H b kind U₁ ell (B.Th ell g ^ 2 • y₁) ∧
      ∀ s < ell, ∃ (N : ℕ) (z : Fin r₂ → PowerSeries O),
        C (ϖ ^ N) • (extL m.prL y₁ - C ((B.ℓ : O) ^ (2 * sig + rr)) • y₂) = B.p s ^ H s • z := by
  have hb₂ := (hBr₂.1 y₂).2 hy₂

  obtain ⟨w, hw⟩ := hPa₂.2 y₂
  have hw1 : ∀ s < ell, S₂.loc s w ∈ dv (B.p s ^ g) (S₂.Nl s) := by
    intro s hs
    have h1 : B.lc ^ sig • S₂.locL s y₂ ∈ dv (B.p s ^ g) (S₂.Nl s) :=
      Submodule.smul_mem _ _ ((hRD₂ s hs).1 (hb₂ s hs))
    have h2 : S₂.loc s w - B.lc ^ sig • S₂.locL s y₂ ∈ dv (B.p s ^ g) (S₂.Nl s) :=
      IteratedPhiHomomorphisms.le_dv _ _ ((hP3₂ s hs).1 (hw s hs))
    have h3 := Submodule.add_mem _ h2 h1
    rwa [sub_add_cancel] at h3
  have hwΘ : (w : V₂) ∈ dv (B.Th ell g) (L₂.N c) := (hP4a₂.2 w).2 hw1

  obtain ⟨x₁, hx₁, hfx⟩ := hP4d _ hwΘ
  have hx₁W : x₁ ∈ L₁.W c ell Λ := hP4a₁.1 hx₁
  have hx₁l := (hP4a₁.2 ⟨x₁, hx₁W⟩).1 hx₁

  obtain ⟨y₁, hy₁⟩ := hPa₁.1 ⟨x₁, hx₁W⟩
  refine ⟨y₁, ?_, ?_⟩
  · apply (hBr₁.1 _).1
    intro s hs
    have h1 : S₁.locL s y₁ ∈ dv (B.p s ^ g) (S₁.Nl s) := by
      have a1 := IteratedPhiHomomorphisms.le_dv (B.p s ^ g) _ ((hP3₁ s hs).1 (hy₁ s hs))
      have a2 := Submodule.smul_mem _ (B.lc ^ sig) (hx₁l s hs)
      have a3 := Submodule.add_mem _ a1 a2
      rwa [sub_add_cancel] at a3
    have h2 : B.p s ^ g • (B.p s ^ g • S₁.locL s y₁) ∈ S₁.Nb s :=
      IteratedPhiHomomorphisms.mem_dv.1 ((hRD₁ s hs).2 (IteratedPhiHomomorphisms.mem_dv.1 h1))
    have hΘ : B.Th ell g = B.p s ^ g * ∏ t ∈ (Finset.range ell).erase s, B.p t ^ g :=
      (Finset.mul_prod_erase _ (fun t => B.p t ^ g) (Finset.mem_range.2 hs)).symm
    have h3 : (B.p s ^ g * ∏ t ∈ (Finset.range ell).erase s, B.p t ^ g) ^ 2 • S₁.locL s y₁ =
        (∏ t ∈ (Finset.range ell).erase s, B.p t ^ g) ^ 2 •
          (B.p s ^ g • (B.p s ^ g • S₁.locL s y₁)) := by
      rw [smul_smul, smul_smul]
      congr 1
      ring
    rw [map_smul, hΘ, h3]
    exact Submodule.smul_mem _ _ h2

  · intro s hs
    apply hFl s hs
    have hfW : h.f x₁ ∈ L₂.W c ell Λ := by
      rw [hfx]
      exact Submodule.smul_mem _ _ w.2
    have e1 := m.loc_comm s hs x₁ hx₁W hfW
    have e2 : S₂.loc s ⟨h.f x₁, hfW⟩ = B.lc ^ rr • S₂.loc s w := by
      rw [← map_smul]
      congr 1
      exact Subtype.ext hfx
    have a1 := hMap s hs _ (hy₁ s hs)
    rw [map_sub, map_smul, e1, e2, m.locL_comm s hs] at a1
    have a2 := Submodule.smul_mem _ (B.lc ^ (sig + rr)) (hw s hs)
    have a3 := Submodule.add_mem _ a1 a2
    rw [map_sub, map_smul]
    convert a3 using 1
    have hexp : 2 * sig + rr = sig + rr + sig := by ring
    rw [← IteratedPhiHomomorphisms.lc_pow, smul_sub, smul_smul, smul_smul, ← pow_add, ← pow_add, hexp]
    abel
end Formalism.ExponentWindows.E.LC
