-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeKillC.kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:24:02.74226+00:00
-- url     : https://prove2.me/submissions/3abbb95c-a972-4608-a11d-d0c9fa761e4a

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Theorems.hex_2e.hex_e7.Thm_GlobalTheory_CompanionTheory_ConeKillC_cls_surj
import Theorems.hex_d3.hex_20.Thm_GlobalTheory_CompanionTheory_ConeKillC_cls_eq_zero
import Theorems.hex_33.hex_d8.Thm_CrystallineSemistableComparison_CechClassBoundaries_cls_eq_zero
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeKillC
universe w
variable {R : Type} [CommRing R]
variable {K L : Cx.{w} R}
namespace GlobalTheory.CompanionTheory.ConeKillC
theorem _root_.solution (t : AD K L) (j : ℕ) (hs : Function.Surjective ((pr t).mapH j)) (x : K.X j) (hx : K.d j x = 0) :
    t.r j x ∈ L.B (j + 1) := by
  obtain ⟨c, hc⟩ := hs (K.cls x hx)
  obtain ⟨⟨b, y⟩, hz, rfl⟩ := cls_surj _ _ c
  have h1 : L.d j b + t.r j y = 0 := congrArg Prod.fst hz
  have h2 : K.d j y = 0 := congrArg Prod.snd hz
  have h3 : K.cls y h2 - K.cls x hx = 0 := sub_eq_zero.2 hc
  have h4 : y - x ∈ K.B j := (cls_eq_zero K (y - x) (by rw [map_sub, h2, hx, sub_zero])).1 h3
  cases j with
  | zero =>
    have e : y - x = 0 := h4
    rw [sub_eq_zero] at e
    subst e
    exact ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right h1).symm⟩
  | succ j =>
    obtain ⟨v, hv⟩ := h4
    refine ⟨t.r j v - b, ?_⟩
    have e : x = y - K.d j v := by rw [hv]; abel
    have := t.anti j v
    rw [e, map_sub, map_sub]
    rw [eq_neg_of_add_eq_zero_left h1]
    rw [eq_neg_of_add_eq_zero_left this]
    abel
end GlobalTheory.CompanionTheory.ConeKillC
