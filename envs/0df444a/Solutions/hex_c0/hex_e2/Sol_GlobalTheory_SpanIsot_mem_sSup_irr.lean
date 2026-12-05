-- Prove2me | solution 1 for GlobalTheory.SpanIsot.mem_sSup_irr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:28:54.509548+00:00
-- url     : https://prove2.me/submissions/b4f43370-8ed2-4589-afc2-3c045fbcd3f2

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicParts
import Theorems.hex_a3.hex_e5.Thm_GlobalTheory_SpanIsot_proj
import Theorems.hex_a8.hex_04.Thm_GlobalTheory_SpanIsot_stab_inf
import Theorems.hex_8b.hex_1e.Thm_GlobalTheory_SpanIsot_stab_orth
import Theorems.hex_08.hex_04.Thm_GlobalTheory_SpanIsot_stab_span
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
variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (ρ : G →* Module.End ℂ V) (hunit : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
variable (K : Subgroup G) (F : Submodule ℂ V) [FiniteDimensional ℂ F]
  (hF : ∀ v, v ∈ F ↔ ∀ k ∈ K, ρ k v = v)
  (horb : ∀ y, ((fun k : G => ρ k y) '' (K : Set G)).Finite)
include hunit hF horb
theorem solution : ∀ x ∈ F, x ∈ sSup {W | IrrSub ρ W} := by
  haveI hfd : ∀ U : Submodule ℂ V, FiniteDimensional ℂ ↥(U ⊓ F) :=
    fun U => Submodule.finiteDimensional_of_le inf_le_right
  suffices key : ∀ d : ℕ, ∀ U : Submodule ℂ V, Stab ρ U → Module.finrank ℂ ↥(U ⊓ F) ≤ d →
      ∀ x ∈ U ⊓ F, x ∈ sSup {W | IrrSub ρ W} by
    intro x hx
    exact key _ ⊤ (fun _ _ _ => Submodule.mem_top) le_rfl x ⟨Submodule.mem_top, hx⟩
  intro d
  induction d with
  | zero =>
    intro U _ hd x hx
    have : U ⊓ F = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hd)
    rw [this, Submodule.mem_bot] at hx
    rw [hx]; exact zero_mem _
  | succ d ih =>
    intro U hU hd x hx
    by_cases hb : U ⊓ F = ⊥
    · rw [hb, Submodule.mem_bot] at hx; rw [hx]; exact zero_mem _
    classical
    have hex : ∃ m, ∃ W : Submodule ℂ V, W ≤ U ∧ Stab ρ W ∧ W ⊓ F ≠ ⊥ ∧
        Module.finrank ℂ ↥(W ⊓ F) = m := ⟨_, U, le_rfl, hU, hb, rfl⟩
    obtain ⟨W, hWU, hWs, hWb, hWm⟩ := Nat.find_spec hex
    set E := W ⊓ F with hE
    set V' := Submodule.span ℂ {v | ∃ g, ∃ s ∈ (E : Set V), v = ρ g s} with hV'
    have hV's : Stab ρ V' := stab_span ρ _
    have hEV' : E ≤ V' := fun e he => Submodule.subset_span ⟨1, e, he, by simp⟩
    have hV'W : V' ≤ W := Submodule.span_le.2 (by rintro _ ⟨g, s, hs, rfl⟩; exact hWs g s hs.1)
    have hirr : IrrSub ρ V' := by
      refine ⟨fun h => hWb (eq_bot_iff.2 (h ▸ hEV')), hV's, fun W' hW'V hW's => ?_⟩
      by_cases hb' : W' ⊓ F = ⊥
      · left
        have hEo : E ≤ W'ᗮ := by
          intro e he
          obtain ⟨u, hu, hu'⟩ := proj ρ hunit K F hF horb hW's he.2
          have hu0 : u = 0 := by rw [hb', Submodule.mem_bot] at hu; exact hu
          rw [Submodule.mem_orthogonal]
          intro w hw
          have := hu' w hw
          rw [hu0, sub_zero] at this
          exact inner_eq_zero_symm.1 this
        have hV'o : V' ≤ W'ᗮ := Submodule.span_le.2 (by
          rintro _ ⟨g, s, hs, rfl⟩; exact stab_orth ρ hunit hW's g s (hEo hs))
        rw [eq_bot_iff]
        intro w hw
        have := hV'o (hW'V hw)
        rw [Submodule.mem_orthogonal] at this
        rw [Submodule.mem_bot]
        exact inner_self_eq_zero.1 (this w hw)
      · right
        have hle : W' ⊓ F ≤ E := inf_le_inf_right F (hW'V.trans hV'W)
        have hmin := Nat.find_min' hex ⟨W', hW'V.trans (hV'W.trans hWU), hW's, hb', rfl⟩
        have heq : W' ⊓ F = E := Submodule.eq_of_le_of_finrank_le hle ((le_of_eq hWm).trans hmin)
        refine le_antisymm hW'V (Submodule.span_le.2 ?_)
        rintro _ ⟨g, s, hs, rfl⟩
        have hs' : s ∈ W' ⊓ F := by rw [heq]; exact hs
        exact hW's g s hs'.1
    obtain ⟨u, hu, hu'⟩ := proj ρ hunit K F hF horb hV's hx.2
    have huS : u ∈ sSup {W | IrrSub ρ W} := (le_sSup (show V' ∈ {W | IrrSub ρ W} from hirr)) hu.1
    have hU2 : Stab ρ (U ⊓ V'ᗮ) := stab_inf ρ hU (stab_orth ρ hunit hV's)
    have hxu : x - u ∈ (U ⊓ V'ᗮ) ⊓ F :=
      ⟨⟨U.sub_mem hx.1 (hWU (hV'W hu.1)), (Submodule.mem_orthogonal' _ _).2 hu'⟩, F.sub_mem hx.2 hu.2⟩
    have hlt : (U ⊓ V'ᗮ) ⊓ F < U ⊓ F := by
      refine lt_of_le_of_ne (inf_le_inf_right F inf_le_left) fun h => hWb ?_
      rw [eq_bot_iff]
      intro e he
      have he2 : e ∈ (U ⊓ V'ᗮ) ⊓ F := by rw [h]; exact ⟨hWU he.1, he.2⟩
      have : e ∈ V'ᗮ := he2.1.2
      rw [Submodule.mem_orthogonal] at this
      exact (Submodule.mem_bot ℂ).2 (inner_self_eq_zero.1 (this e (hEV' he)))
    have hd2 : Module.finrank ℂ ↥((U ⊓ V'ᗮ) ⊓ F) ≤ d := by
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    have h5 := ih _ hU2 hd2 (x - u) hxu
    have : x = (x - u) + u := by abel
    rw [this]; exact add_mem h5 huS
