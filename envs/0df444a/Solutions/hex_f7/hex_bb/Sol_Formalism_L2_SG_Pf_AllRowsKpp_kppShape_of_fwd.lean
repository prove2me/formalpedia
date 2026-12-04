-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsKpp.kppShape_of_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:25:11.895064+00:00
-- url     : https://prove2.me/submissions/f17525a5-6bcf-48ff-bdd0-d380c7f3cb48

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Theorems.hex_52.hex_6d.Thm_Formalism_L2_SG_Pf_AllRowsKpp_card_JJ
import Theorems.hex_04.hex_ec.Thm_Formalism_L2_SG_Pf_AllRowsKpp_le2
import Theorems.hex_be.hex_57.Thm_Formalism_L2_SG_Pf_AllRowsKpp_idx2
import Theorems.hex_5a.hex_59.Thm_Formalism_L2_SG_Pf_AllRowsKpp_levelSubgroup_relIndex_eq
import Theorems.hex_c3.hex_6e.Thm_Formalism_L2_SG_Pf_AllRowsRhoX_rhoX_eq_one_iff
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_66.hex_53.Thm_Formalism_SLP_GlobalBoundRefinements_P_JJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKpp
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin
variable {D : D7}
open PI.MassDataKppVolLemmas
variable (X : HidaSetting D)
variable {X}
namespace Formalism.L2.SG.Pf.AllRowsKpp
theorem _root_.solution (hS : Function.Surjective (rhoX X)) (hF : KppFwd X) : KppShape X := by
  classical
  obtain ⟨P, ψ, hψ, hF⟩ := hF
  refine ⟨P, ψ, hψ, fun x => ⟨⟨fun hx => (hF x hx).1, fun hJ => ?_⟩, fun hx => (hF x hx).2⟩⟩
  set R : Finset (G0g D.nd) := Finset.univ.filter fun γ => γ ∈ (rho2 X).range with hR
  have hRsub : R ⊆ JJ P := by
    intro γ hγ
    rw [hR, Finset.mem_filter] at hγ
    obtain ⟨y, rfl⟩ := hγ.2
    unfold JJ
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hF (Subgroup.inclusion (le3 X) y) y.2).1⟩
  have hRcard : R.card = (JJ P).card := by
    rw [card_JJ, ← levelSubgroup_relIndex_eq hS, idx2, hR, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have hEq : R = JJ P := Finset.eq_of_subset_of_card_le hRsub hRcard.ge
  have hmem : rhoX X x ∈ R := by
    rw [hEq]; unfold JJ; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hJ⟩
  rw [hR, Finset.mem_filter] at hmem
  obtain ⟨y, hy⟩ := hmem.2
  have h1 : rhoX X ((Subgroup.inclusion (le3 X) y)⁻¹ * x) = 1 := by
    rw [map_mul, map_inv, ← hy]
    show (rhoX X (Subgroup.inclusion (le3 X) y))⁻¹ * rhoX X (Subgroup.inclusion (le3 X) y) = 1
    exact inv_mul_cancel _
  have h2 := (rhoX_eq_one_iff X _).1 h1
  have h3 : ((Subgroup.inclusion (le3 X) y)⁻¹ * x : KSub X.B.I).1 ∈ concreteLevelAdelicSubset X := le2 X h2
  have h4 : (y : X.B.I.Gf) * ((Subgroup.inclusion (le3 X) y)⁻¹ * x : KSub X.B.I).1 ∈ concreteLevelAdelicSubset X := (concreteLevelAdelicSubset X).mul_mem y.2 h3
  have e : (y : X.B.I.Gf) * ((Subgroup.inclusion (le3 X) y)⁻¹ * x : KSub X.B.I).1 = x := by
    show (y : X.B.I.Gf) * ((y : X.B.I.Gf)⁻¹ * (x : X.B.I.Gf)) = x
    group
  rw [e] at h4
  exact h4
end Formalism.L2.SG.Pf.AllRowsKpp
