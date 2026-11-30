-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds.mem_mulL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:22:35.754423+00:00
-- url     : https://prove2.me/submissions/d834cac0-4c26-4a05-aaf6-36189331de0c

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds
open PowerSeries GlobalTheory.BK
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds
theorem _root_.solution {P : PhiMod O K l e a ι} {f : K⟦X⟧} {x : Vec K a ι} :
    x ∈ mulL P f ↔ ∃ y ∈ P.L, f • y = x := by
  simp only [mulL, Submodule.mem_map, Submodule.restrictScalars_mem, LinearMap.restrictScalars_apply,
    mulV_apply]
end GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds
