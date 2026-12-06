-- Prove2me | solution 2 for GlobalTheory.SpanIsot.span_isotIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:46:18.513898+00:00
-- url     : https://prove2.me/submissions/b1427d9b-2ce7-4bb4-ba96-8c218eae84fc

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicParts
import Theorems.hex_c0.hex_e2.Thm_GlobalTheory_SpanIsot_mem_sSup_irr
import Theorems.hex_e2.hex_6e.Thm_GlobalTheory_SpanIsot_irr_le_isotIn
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_de.hex_2f.Thm_GlobalTheory_IsotOrth_orbit_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.SpanIsot
open Formalism.L2.NG Formalism.AUTREP Formalism.IndefR.principalLevelFrame
namespace GlobalTheory.SpanIsot
theorem _root_.solution : ∀ (D : D7) (n : ℕ) (A : Type) [AddCommGroup A] [Module ℂ A] (ρ : Formalism.AUTREP.GAf D.host.E n →* Module.End ℂ A) (C : Submodule ℂ A) (B : A → A → ℂ), (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ c : ℂ, B x (y + c • z) = B x y + c * B x z) → (∀ x ∈ C, ∀ y ∈ C, B x y = starRingEnd ℂ (B y x)) → (∀ x ∈ C, x ≠ 0 → 0 < (B x x).re) → (∀ h, ∀ x ∈ C, ρ h x ∈ C) → (∀ h, ∀ x ∈ C, ∀ y ∈ C, B (ρ h x) (ρ h y) = B x y) → (∀ N : ℕ, 0 < N → FiniteDimensional ℂ ↥(Submodule.span ℂ {x | x ∈ C ∧ ∀ κ, Formalism.L2.NG.Cong D.host.E n N κ → ρ κ x = x})) → (∀ x ∈ C, ∃ N : ℕ, 0 < N ∧ ∀ κ, Formalism.L2.NG.Cong D.host.E n N κ → ρ κ x = x) → ∀ x ∈ C, x ∈ ⨆ π : Formalism.L2.NG.FinTyp D.host.E n, principalLevelFrame.isotIn (D := D) ρ C π := by
  intro D n A _ _ ρ C B h1 h2 h3 h4 h5 h6 h7 x hx
  obtain ⟨N, hN, hxN⟩ := h7 x hx
  let core := GlobalTheory.IsotOrth.coreOf C B h1 h2 h3
  letI : NormedAddCommGroup C := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ C := InnerProductSpace.ofCore core.toCore
  let ρC := GlobalTheory.IsotOrth.rhoC ρ C h4
  have hρC : ∀ g (c : C), ((ρC g c : C) : A) = ρ g c := fun g c => rfl
  have hunit : ∀ g (x y : C), inner ℂ (ρC g x) (ρC g y) = inner ℂ x y := fun g x y => h5 g x x.2 y y.2
  let F : Submodule ℂ C := fixN ρC N
  haveI := h6 N hN
  let ι : F →ₗ[ℂ] ↥(Submodule.span ℂ {x | x ∈ C ∧ ∀ κ, Cong D.host.E n N κ → ρ κ x = x}) :=
    (C.subtype.comp F.subtype).codRestrict _ (fun w => Submodule.subset_span ⟨w.1.2, fun κ hκ => by
      have := congrArg Subtype.val (w.2 κ hκ)
      exact this⟩)
  have hι : Function.Injective ι := fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  haveI : FiniteDimensional ℂ F := FiniteDimensional.of_injective ι hι
  have hF : ∀ v, v ∈ F ↔ ∀ k ∈ GlobalTheory.IsotOrth.congSub D.host.E n N, ρC k v = v := fun v => Iff.rfl
  have horb : ∀ y : C, ((fun k => ρC k y) '' (GlobalTheory.IsotOrth.congSub D.host.E n N : Set (GAf D.host.E n))).Finite := by
    intro y
    obtain ⟨N', hN', hy⟩ := h7 y y.2
    refine (GlobalTheory.IsotOrth.orbit_finite ρC hN' y (fun κ hκ => Subtype.ext (hy κ hκ))).subset ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, hk.1, rfl⟩
  have hmem := mem_sSup_irr ρC hunit _ F hF horb ⟨x, hx⟩ (fun κ hκ => Subtype.ext (hxN κ hκ))
  have hle : sSup {W | IrrSub ρC W} ≤
      (⨆ π : FinTyp D.host.E n, isotIn (D := D) ρ C π).comap C.subtype := by
    refine sSup_le fun W hW => ?_
    rw [← Submodule.map_le_iff_le_comap]
    obtain ⟨hW0, hWs, hWi⟩ := hW
    obtain ⟨π, hπ⟩ := irr_le_isotIn ρ C h7 (W.map C.subtype) (Submodule.map_subtype_le _ _)
      (by
        intro h
        obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
        have : ((w : C) : A) ∈ W.map C.subtype := ⟨w, hw, rfl⟩
        rw [h, Submodule.mem_bot] at this
        exact hw0 (Subtype.ext this))
      (by
        rintro h _ ⟨w, hw, rfl⟩
        exact ⟨ρC h w, hWs h w hw, rfl⟩)
      (by
        intro W' hW'W hW's
        have hs : Stab ρC (W'.comap C.subtype) := fun g c hc => by
          show ((ρC g c : C) : A) ∈ W'
          rw [hρC]
          exact hW's g _ hc
        have hle' : W'.comap C.subtype ≤ W := by
          intro c hc
          obtain ⟨w, hw, e⟩ := hW'W hc
          have : w = c := Subtype.ext e
          rw [← this]
          exact hw
        rcases hWi _ hle' hs with h | h
        · left
          rw [eq_bot_iff]
          intro a ha
          obtain ⟨w, _, rfl⟩ := hW'W ha
          have : w ∈ W'.comap C.subtype := ha
          rw [h, Submodule.mem_bot] at this
          rw [Submodule.mem_bot, this]
          rfl
        · right
          refine le_antisymm hW'W ?_
          rintro _ ⟨w, hw, rfl⟩
          have : w ∈ W'.comap C.subtype := by rw [h]; exact hw
          exact this)
    exact hπ.trans (le_iSup (fun π : FinTyp D.host.E n => isotIn (D := D) ρ C π) π)
  exact hle hmem
end GlobalTheory.SpanIsot
