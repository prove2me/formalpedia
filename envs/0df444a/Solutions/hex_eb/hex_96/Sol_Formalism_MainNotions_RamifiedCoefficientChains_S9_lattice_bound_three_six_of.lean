-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.lattice_bound_three_six_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:28:04.638176+00:00
-- url     : https://prove2.me/submissions/21f21298-b96b-4733-9cdf-cf6a52f89dab

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_5b.hex_99.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_bound_three_five_add_six_le
import Theorems.hex_6c.hex_86.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_inPN_smul
import Theorems.hex_f3.hex_72.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_inI_smul
import Theorems.hex_da.hex_6c.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_inI_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
theorem _root_.solution [NeZero n] (W : LocWach PD LL O v n) (h345 : WachVectorLiftingBound W) (h6 : LatticeBoundSix W) :
    WachVectorSubmoduleChainBound W := by
  intro d T₁ T₂ F b S η m hset
  obtain ⟨e₂, he₂, H345⟩ := h345 d T₁ T₂ F b S η m hset
  obtain ⟨e₆, he₆, H6⟩ := h6 d T₁ T₂ F b S η m hset
  have hl : 11 ≤ PD.p := hset.2.1
  refine ⟨e₆ + e₂, ?_, ?_⟩
  · have := bound_three_five_add_six_le PD.p hl (hpar n b S) η S
    push_cast
    linarith
  intro c hc FF _ _ _ _ Fs w hw
  obtain ⟨⟨F₁, h₁, y, hch₁, hy⟩, hy0⟩ := H345 c hc FF Fs w hw
  refine ⟨?_, fun hm f j => ?_⟩
  · let w' : ↥F₁ →ₗ[O] W.DD T₂ := ((PD.p : O) ^ e₂) • (w ∘ₗ Submodule.inclusion h₁) -
      ((W.map F).restrictScalars O) ∘ₗ y
    have hw' : ∀ f : ↥F₁, w' f = ((PD.p : O) ^ e₂) • w (Submodule.inclusion h₁ f) -
        W.map F (y f) := fun f => rfl
    obtain ⟨⟨F₂, h₂, hch₂, hx⟩, -⟩ :=
      H6 c hc FF F₁ w' (fun f => by rw [hw']; exact (hy f).2)
    refine ⟨F₂, h₂.trans h₁, hch₁.trans hch₂, fun f j => ?_⟩
    obtain ⟨x, hxI, hxP⟩ := hx f
    have hyI := (hy (Submodule.inclusion h₂ f)).1
    refine ⟨((PD.p : O) ^ j) • (((PD.p : O) ^ e₆) • y (Submodule.inclusion h₂ f) + x),
      inI_smul W T₁ _ (inI_add W T₁ (inI_smul W T₁ _ hyI) hxI), ?_⟩
    have hinc : Submodule.inclusion h₁ (Submodule.inclusion h₂ f) =
        Submodule.inclusion (h₂.trans h₁) f := rfl
    have key : ((PD.p : O) ^ (j + (e₆ + e₂))) • w (Submodule.inclusion (h₂.trans h₁) f) -
        W.map F (((PD.p : O) ^ j) • (((PD.p : O) ^ e₆) • y (Submodule.inclusion h₂ f) + x)) =
        ((PD.p : O) ^ j) • (((PD.p : O) ^ e₆) • w' (Submodule.inclusion h₂ f) - W.map F x) := by
      rw [hw', hinc, LinearMap.map_smul_of_tower, map_add, LinearMap.map_smul_of_tower]
      module
    rw [key]
    exact inPN_smul W T₂ _ hxP
  · obtain ⟨y0, hy0'⟩ := hy0 hm
    let w'' : ↥Fs →ₗ[O] W.DD T₂ := ((PD.p : O) ^ (e₂ + S)) • w -
      ((W.map F).restrictScalars O) ∘ₗ y0
    have hw'' : ∀ f : ↥Fs, w'' f = ((PD.p : O) ^ (e₂ + S)) • w f - W.map F (y0 f) := fun f => rfl
    obtain ⟨x, hxI, hxP⟩ :=
      (H6 c hc FF Fs w'' (fun f => by rw [hw'']; exact (hy0' f).2)).2 hm f
    refine ⟨((PD.p : O) ^ j) • (((PD.p : O) ^ (e₆ + 2 * S)) • y0 f + x),
      inI_smul W T₁ _ (inI_add W T₁ (inI_smul W T₁ _ (hy0' f).1) hxI), ?_⟩
    have key : ((PD.p : O) ^ (j + (e₆ + e₂) + 3 * S)) • w f -
        W.map F (((PD.p : O) ^ j) • (((PD.p : O) ^ (e₆ + 2 * S)) • y0 f + x)) =
        ((PD.p : O) ^ j) • (((PD.p : O) ^ (e₆ + 2 * S)) • w'' f - W.map F x) := by
      rw [hw'', LinearMap.map_smul_of_tower, map_add, LinearMap.map_smul_of_tower]
      module
    rw [key]
    exact inPN_smul W T₂ _ hxP
end Formalism.MainNotions.RamifiedCoefficientChains.S9
