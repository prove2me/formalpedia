-- Prove2me | solution 1 for PositivityTheory.HtPt.Mb.LPulllocCentre.pullLoc_eq_span_centre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:37:40.15655+00:00
-- url     : https://prove2.me/submissions/f7359c3d-ba67-4c2d-a459-9870a2c5e36a

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_43.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLPulllocCentre
import Theorems.hex_a2.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Lat_pullLoc_eq_span_of_ctr
import Theorems.hex_dc.hex_cc.Thm_PositivityTheory_HtPt_Ma_reg_le_spec
import Theorems.hex_43.hex_2f.Thm_PositivityTheory_HtPt_Ma_regat_loc
import Theorems.hex_4e.hex_a7.Thm_PositivityTheory_HtPt_Mb_centre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LPulllocCentre
namespace PositivityTheory.HtPt.Mb.LPulllocCentre
theorem _root_.solution : ∀ (o : Type) [CommRing o] (Ω : Type) [Field Ω] [Algebra o Ω] (κ : Type) [Finite κ] (x : κ → Ω) (M : PModel o x) (E : Type) [AddCommGroup E] [Module Ω E] (L : Lat M.ξ E) (X' : Scheme.{0}) (Ω' : Type) [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (i : Ω →+* Ω') (F : Type) [AddCommGroup F] [Module Ω' F] (j : E →+ F) (p₀ : Cpt M.ξ) (p' : Cpt ξ'), L.IsCohOn Set.univ → ((∀ a ∈ regAt M.ξ p₀, i a ∈ regAt ξ' p') ∧ ∀ a ∈ regAt M.ξ p₀, unitAt ξ' p' (i a) → unitAt M.ξ p₀ a) → L.pullLoc ξ' i j p' = Submodule.span (regAt ξ' p') (j '' (L p₀ : Set E)) := by
  intro o _ Ω _ _ κ _ x M E _ _ L X' Ω' _ ξ' i F _ _ j p₀ p' hcoh hdom
  obtain ⟨hd1, hd2⟩ := hdom
  obtain ⟨c, hc⟩ := M.tie.cover p₀
  have hcx : x c ≠ 0 := hc.1
  have hch0 : ∀ a ∈ chRing o x c, a ∈ regAt M.ξ p₀ := fun a ha => (M.tie.ring c hcx a).1 ha p₀ hc
  have hctr : p' ∈ ctrSet o x i ξ' := ⟨c, hcx, fun a ha => hd1 a (hch0 a ha)⟩
  obtain ⟨p₁, ⟨h11, -⟩, h13, h14⟩ := PositivityTheory.HtPt.Mb.centre o Ω κ x M X' Ω' ξ' i p' hctr
  have hp1c : InChart M.ξ x c p₁ := h14 c hcx fun k => hd1 _ (hc.2 k)
  have hle : regAt M.ξ p₁ ≤ regAt M.ξ p₀ := by
    intro a ha
    obtain ⟨u, hu, v, hv, hvu, rfl⟩ := ((PositivityTheory.HtPt.Ma.regat_loc o Ω κ x M c p₁ hp1c).2 a).1 ha
    have hiv : unitAt ξ' p' (i v) :=
      ⟨(map_ne_zero i).2 hvu.1, h11 _ hvu.2.1, by rw [← map_inv₀]; exact h11 _ hvu.2.2⟩
    have hv0 : unitAt M.ξ p₀ v := hd2 v (hch0 v hv) hiv
    rw [div_eq_mul_inv]
    exact mul_mem (hch0 u hu) hv0.2.2
  have hsp : p₀.1 ⤳ p₁.1 := (PositivityTheory.HtPt.Ma.reg_le_spec o Ω κ x M p₁ p₀).1 hle
  have hstalk : ∀ p : Cpt M.ξ, (∀ a ∈ regAt M.ξ p, i a ∈ regAt ξ' p') → ∀ e ∈ L p, e ∈ L p₀ := by
    intro p hp e he
    have hs : p₀.1 ⤳ p.1 := hsp.trans (h13 p hp)
    obtain ⟨U, hU, n, b, hb⟩ := hcoh p (Set.mem_univ p)
    have h0U : p₀.1 ∈ U := hs.mem_open U.isOpen hU
    have hreg : regAt M.ξ p ≤ regAt M.ξ p₀ := (PositivityTheory.HtPt.Ma.reg_le_spec o Ω κ x M p p₀).2 hs
    rw [hb p (Set.mem_univ p) hU] at he
    rw [hb p₀ (Set.mem_univ p₀) h0U]
    induction he using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul a y _ hy => exact Submodule.smul_mem _ (⟨a, hreg a.2⟩ : regAt M.ξ p₀) hy
  exact Lat.pullLoc_eq_span_of_ctr j ⟨hd1, hd2⟩ fun p hp => hstalk p hp.1
end PositivityTheory.HtPt.Mb.LPulllocCentre
