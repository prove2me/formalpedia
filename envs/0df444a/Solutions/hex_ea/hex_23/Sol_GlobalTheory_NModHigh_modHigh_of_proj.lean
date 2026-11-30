-- Prove2me | solution 1 for GlobalTheory.NModHigh.modHigh_of_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:43:44.939053+00:00
-- url     : https://prove2.me/submissions/a0a08d84-83fa-4bd5-8a03-1822cdc682d5

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_be.hex_ac.Thm_GlobalTheory_NModHigh_part_top
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_NModHigh_mem_part_sup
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
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime]
namespace GlobalTheory.NModHigh
theorem _root_.solution {P : PhiMod O K l e a ι} {W : Submodule K (Vec K a ι)}
    (π : Vec K a ι →ₗ[K] Vec K a ι) (hπW : ∀ v, π v ∈ W) (hπ : ∀ v ∈ W, π v = v)
    (hL : ∀ v ∈ P.L, π v ∈ P.L) (hH : ∀ v ∈ MMHigh P, π v ∈ MMHigh P)
    (hu : ∀ i, ∀ v ∈ uL P i, π v ∈ uL P i) (hW : ∀ v ∈ W, P.conn v ∈ W) (h : ModHigh P ⊤) :
    ModHigh P W := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [part_top] at h1 h2 h3 h4 h5 h6
  refine ⟨le_antisymm ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx, hxW⟩ := Submodule.mem_inf.1 hx
    rw [h1] at hx
    exact mem_part_sup π hπW hπ hL hH hx hxW
  · refine sup_le (inf_le_inf_right _ ?_) (inf_le_inf_right _ ?_) <;> rw [h1]
    exacts [le_sup_left, le_sup_right]
  · rw [← h2]
    exact (inf_inf_distrib_right _ _ _).symm
  · intro x hx
    obtain ⟨hx, hxW⟩ := Submodule.mem_inf.1 hx
    exact Submodule.mem_inf.2 ⟨h3 x hx, hW x hxW⟩
  · intro x hx
    obtain ⟨hx, hxW⟩ := Submodule.mem_inf.1 hx
    exact Submodule.mem_inf.2 ⟨h4 x hx, hW x hxW⟩
  · intro i x hx
    have hxW : x ∈ W := (sup_le inf_le_right inf_le_right : part W (uL P i) ⊔ part W (MMHigh P) ≤
      W.restrictScalars O) hx
    have hx' := (sup_le_sup inf_le_left inf_le_left : part W (uL P i) ⊔ part W (MMHigh P) ≤
      uL P i ⊔ MMHigh P) hx
    exact mem_part_sup π hπW hπ (hu i) hH (h5 i x hx') (hW x hxW)
  · intro i hi x hx
    obtain ⟨hx, hxW⟩ := Submodule.mem_inf.1 hx
    exact mem_part_sup π hπW hπ (hu (i + 1)) hH (h6 i hi x hx)
      (sub_mem (hW x hxW) (nsmul_mem (show x ∈ W from hxW) i))
end GlobalTheory.NModHigh
