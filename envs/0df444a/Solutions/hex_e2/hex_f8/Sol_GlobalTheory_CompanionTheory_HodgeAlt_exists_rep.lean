-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HodgeAlt.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T22:27:47.621051+00:00
-- url     : https://prove2.me/submissions/621b6f2c-c447-4e78-842c-05ab1b6168ff

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_58.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfRTensor
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_d5.hex_08.Thm_GlobalTheory_CatCoh_cup_mk
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_fc.hex_00.Thm_GlobalTheory_CechDR_IsPull1_cup
import Theorems.hex_f6.hex_3d.Thm_GlobalTheory_CechDR_IsPull1_toO
import Theorems.hex_85.hex_90.Thm_GlobalTheory_CechDR_cupHyp_mk
import Theorems.hex_1c.hex_97.Thm_GlobalTheory_CechDR_toO_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open KaehlerDifferential
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HodgeAlt
variable {R : Type} [CommRing R] {C D : Type} [Category.{0} C] [Category.{0} D]
  {F : C ⥤ CommAlgCat.{0} R} {G : D ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.HodgeAlt
theorem _root_.solution (hcup : ∀ c, cup F c c = 0) (c : Hyp1 F) :
    ∃ z : cechDeRhamTotalCocyclesTwo F, z.1.1 = 0 ∧ Hyp2.mk F z = cupHyp F c c := by
  obtain ⟨c, rfl⟩ := Hyp1.mk_surjective F c
  have h := hcup (toO F (Hyp1.mk F c))
  rw [toO_mk, cup_mk] at h
  obtain ⟨f, hf⟩ := H2.mk_eq_zero.1 h
  refine ⟨cupZZ F c c - ⟨dTot1 F (f, 0), dTot1_mem F _⟩, ?_, ?_⟩
  · funext T T' T'' φ ψ
    have := congrFun (congrFun (congrFun (congrFun (congrFun hf T) T') T'') φ) ψ
    change (cupTot F c.1 c.1).1 T T' T'' φ ψ - d1 F f T T' T'' φ ψ = 0
    rw [this]
    exact sub_self _
  · have : Hyp2.mk F ⟨dTot1 F (f, 0), dTot1_mem F _⟩ = 0 := Hyp2.mk_eq_zero.2 ⟨_, rfl⟩
    rw [map_sub, this, sub_zero, cupHyp_mk]
end GlobalTheory.CompanionTheory.HodgeAlt
