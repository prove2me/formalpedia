-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.relInj_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:16:53.710583+00:00
-- url     : https://prove2.me/submissions/fb75b453-ad3a-423e-8482-26a065e97b56

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
import Theorems.hex_f8.hex_51.Thm_CrystallineSemistableComparison_Onto_capU_eq
import Theorems.hex_72.hex_aa.Thm_CrystallineSemistableComparison_Onto_capU_pre
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution (hSL : SiteLaws) (hIso : IsoBij) (hCL : ChartLaws) (hCB : ChartBij)
    (K : Type) [Field K] [CharZero K] (W Z Y : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (i : W ⟶ Z) (π : Y ⟶ Z) (D : E.LineData Y) (d : ℕ) (hd : 0 < d) (B : Blow q i π D d) [DecidableEq (Option B.ι)]
    (hQ : Cosieve (On q i)) (hQ' : Cosieve (On (π ≫ q) (pullback.snd i π))) (S : Finset (Option B.ι)) (hS : S.Nonempty)
    (a : ℕ)
    (h : ∀ T, capU (fun o => inU (π ≫ q) (π ⁻¹ᵁ optU B o)) S T →
      capU (fun o => inU q (optU B o)) S ((smS π rfl).G.obj T))
    (h' : ∀ T, On (π ≫ q) (pullback.snd i π) T → On q i ((smS π rfl).G.obj T)) (n : ℕ) :
    Function.Bijective ((pullRC π rfl a (U := capU (fun o => inU q (optU B o)) S)
      (U' := capU (fun o => inU (π ≫ q) (π ⁻¹ᵁ optU B o)) S) hQ hQ' h h').mapH n) := by
  revert h
  rw [capU_eq hSL q (optU B) S hS, capU_pre hSL q π (optU B) S hS]
  intro h
  by_cases hn : none ∈ S
  · exact hIso K Z Y q π B.U (S.inf (optU B)) B.iso (Finset.inf_le (f := optU B) hn) (On q i)
      (On (π ≫ q) (pullback.snd i π)) hQ hQ'
      (fun T hT => ((hSL K W Z Y q i π).2.2.2.2.2 T).2 hT) a h h' n
  · obtain ⟨o, ho⟩ := hS
    obtain ⟨α, rfl⟩ : ∃ α, o = some α := by
      cases o with
      | none => exact absurd ho hn
      | some α => exact ⟨α, rfl⟩
    haveI := B.closed
    haveI : Z.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
    have haff : IsAffineOpen (S.inf (optU B)) := by
      rw [Finset.inf_eq_iInf]
      have := IsAffineOpen.biInf (X := Z) (S : Set (Option B.ι)) S.finite_toSet ⟨_, ho⟩ (U := optU B)
        (fun o' ho' => by
          cases o' with
          | none => exact absurd ho' hn
          | some β => exact (B.c β).affine)
      simpa using this
    obtain ⟨c', -, -⟩ := (hCL K W Z Y q i π d (B.V α) (B.c α)).1 (S.inf (optU B))
      (Finset.inf_le (f := optU B) ho) haff
    exact hCB K W Z Y q i π d hd (S.inf (optU B)) ⟨c'⟩ hQ hQ' a h h' n
end CrystallineSemistableComparison.Onto
