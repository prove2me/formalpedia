-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.step3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:59:16.529404+00:00
-- url     : https://prove2.me/submissions/d985c3d5-82e1-4f0c-9a7b-a8cc6b1056bd

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Theorems.hex_61.hex_c3.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_le_dv
import Theorems.hex_61.hex_ac.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_lc_pow
import Theorems.hex_c4.hex_42.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_lc_smul_mem
import Theorems.hex_81.hex_1e.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_map_mem_arcSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V₁ V₂ : Type} [AddCommGroup V₁]
  [Module (PowerSeries O) V₁] [AddCommGroup V₂] [Module (PowerSeries O) V₂]
  {L₁ : Lat B n V₁} {L₂ : Lat B n V₂} {h : LatHom L₁ L₂} {c : ZMod n} {ell : ℕ}
  {Λ : PowerSeries O} {r₁ r₂ : ℕ} {S₁ : LevelData L₁ c ell Λ r₁} {S₂ : LevelData L₂ c ell Λ r₂}
namespace Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
theorem _root_.solution (m : LevelMap h S₁ S₂) (g sig rr a₀ : ℕ) (ϖ : O) (H b : ℕ → ℕ) (kind : ℕ → Kind)
    (U₁ : ℕ → Submodule O (Fin r₁ → O)) (U₂ : ℕ → Submodule O (Fin r₂ → O))
    (hRD₁ : S₁.RD g) (hRD₂ : S₂.RD g) (hPa₁ : S₁.Partner sig) (hPa₂ : S₂.Partner sig)
    (hP3₁ : S₁.P3) (hP3₂ : S₂.P3) (hP4a₁ : S₁.DivisibleIff g) (hP4a₂ : S₂.DivisibleIff g)
    (hBr₁ : S₁.Bridge ϖ H b kind U₁) (hBr₂ : S₂.Bridge ϖ H b kind U₂) (hFl : m.MapFl)
    (hP4d : h.LiftsDivisible c ell g rr) (hCL : ConstLift ϖ B.ℓ B.p H b kind U₁ U₂ ell a₀ m.prL)
    (x' : ↥(L₂.W c ell Λ)) (hx' : ∀ s < ell, InSum (S₂.Dc s) (S₂.Nb s) (S₂.loc s x')) :
    ∃ z : ↥(L₁.W c ell Λ), h.f (z : V₁) = B.lc ^ (2 * sig + 2 * a₀ + rr) • (x' : V₂) ∧
      ∀ s < ell, InSum (S₁.Dc s) (dv (B.p s ^ g) (S₁.Nl s)) (S₁.loc s z) := by
  obtain ⟨y, hy⟩ := hPa₂.1 x'
  have hyII : ∀ s < ell, InSum (S₂.Dc s) (S₂.Nb s) (S₂.locL s y) := by
    intro s hs
    obtain ⟨d, hd, hm⟩ := hx' s hs
    refine ⟨B.lc ^ sig • d, lc_smul_mem B sig _ hd, ?_⟩
    have e : S₂.locL s y - B.lc ^ sig • d
        = (S₂.locL s y - B.lc ^ sig • S₂.loc s x') + B.lc ^ sig • (S₂.loc s x' - d) := by
      rw [smul_sub]; abel
    rw [e]
    exact (S₂.Nb s).add_mem ((hP3₂ s hs).2 (hy s hs)) ((S₂.Nb s).smul_mem _ hm)
  obtain ⟨y₁, ν, hII₁, hNN, hyeq⟩ := hCL y ((hBr₂.2 y).1 hyII)
  have hy₁ := (hBr₁.2 y₁).2 hII₁
  have hν := (hBr₂.1 ν).2 hNN
  obtain ⟨x₁, hx₁⟩ := hPa₁.2 y₁
  let hx : ↥(L₂.W c ell Λ) := ⟨h.f x₁, map_mem_arcSpan h c ell Λ _ x₁.2⟩
  let Δ : ↥(L₂.W c ell Λ) := B.lc ^ (2 * sig + 2 * a₀) • x' - hx
  have hΔ : ∀ s < ell, S₂.loc s Δ ∈ S₂.Nb s := by
    intro s hs
    have a1 := (hP3₂ s hs).2 (hy s hs)
    have a2 := (hP3₂ s hs).2 (hFl s hs _ (hx₁ s hs))
    rw [map_sub, map_smul, m.loc_comm s hs x₁.1 x₁.2 (map_mem_arcSpan h c ell Λ _ x₁.2),
      m.locL_comm s hs] at a2
    have heq := congrArg (S₂.locL s) hyeq
    rw [map_add, map_smul, map_smul, ← lc_pow] at heq
    have key : S₂.loc s Δ = -(B.lc ^ (sig + 2 * a₀) • (S₂.locL s y - B.lc ^ sig • S₂.loc s x'))
        - (S₂.loc s hx - B.lc ^ sig • S₂.locL s (extL m.prL y₁))
        + (B.lc ^ sig * B.lc ^ (2 * a₀)) • S₂.locL s ν := by
      show S₂.loc s (B.lc ^ (2 * sig + 2 * a₀) • x' - hx) = _
      have h1 : B.lc ^ (sig + 2 * a₀) • S₂.locL s y = B.lc ^ sig • S₂.locL s (extL m.prL y₁)
          + (B.lc ^ sig * B.lc ^ (2 * a₀)) • S₂.locL s ν := by
        rw [pow_add, mul_smul, heq, smul_add, mul_smul]
      have h2 : B.lc ^ (sig + 2 * a₀) • B.lc ^ sig • S₂.loc s x'
          = B.lc ^ (2 * sig + 2 * a₀) • S₂.loc s x' := by
        rw [smul_smul, ← pow_add]
        congr 2
        omega
      rw [map_sub, map_smul, smul_sub, h1, h2]
      abel
    rw [key]
    exact (S₂.Nb s).add_mem ((S₂.Nb s).sub_mem ((S₂.Nb s).neg_mem ((S₂.Nb s).smul_mem _ a1)) a2)
      ((S₂.Nb s).smul_mem _ (hν s hs))
  have hΔTh : (Δ : V₂) ∈ dv (B.Th ell g) (L₂.N c) :=
    (hP4a₂.2 Δ).2 fun s hs => (hRD₂ s hs).1 (hΔ s hs)
  obtain ⟨Δ₁, hΔ₁, hΔim⟩ := hP4d _ hΔTh
  let D1 : ↥(L₁.W c ell Λ) := ⟨Δ₁, hP4a₁.1 hΔ₁⟩
  have hD1 := (hP4a₁.2 D1).1 hΔ₁
  refine ⟨B.lc ^ rr • x₁ + D1, ?_, ?_⟩
  · show h.f (B.lc ^ rr • (x₁ : V₁) + Δ₁) = _
    rw [map_add, map_smul, hΔim]
    show B.lc ^ rr • h.f x₁ + B.lc ^ rr • (B.lc ^ (2 * sig + 2 * a₀) • (x' : V₂) - h.f x₁) = _
    rw [smul_sub, smul_smul, ← pow_add, add_sub_cancel, add_comm rr]
  · intro s hs
    obtain ⟨d, hd, hm⟩ := hy₁ s hs
    refine ⟨B.lc ^ rr • B.lc ^ sig • d, lc_smul_mem B rr _ (lc_smul_mem B sig _ hd), ?_⟩
    have e : S₁.loc s (B.lc ^ rr • x₁ + D1) - B.lc ^ rr • B.lc ^ sig • d
        = B.lc ^ rr • (S₁.loc s x₁ - B.lc ^ sig • S₁.locL s y₁)
          + B.lc ^ rr • B.lc ^ sig • (S₁.locL s y₁ - d) + S₁.loc s D1 := by
      rw [map_add, map_smul]
      simp only [smul_sub]
      abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ((hRD₁ s hs).1 hm)))) (hD1 s hs)
    exact le_dv _ _ ((hP3₁ s hs).1 (hx₁ s hs))
end Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
