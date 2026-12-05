-- Prove2me | solution 1 for GlobalTheory.UnitaryAvg.support_colSub_bdd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:11:05.667766+00:00
-- url     : https://prove2.me/submissions/27aa15aa-2c75-4ab2-b2ac-40bf9fe96696

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_67.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSFockColumnSubstitutionUnitaryStatement
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAverageKillsFockComplementRelInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.UnitaryAvg
open MvPolynomial GlobalTheory.MinorFrame
open scoped Pointwise
variable {ι : Type} [Fintype ι]
theorem solution {d a : ℕ} (P : Pol ι d a) :
    ∃ S : Finset (Var ι d a →₀ ℕ), ∀ u : ι → Matrix (Fin a) (Fin a) ℂ, (colSub u P).support ⊆ S := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨(C c : Pol ι d a).support, fun u => by rw [algHom_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨S, hS⟩ := hp
    obtain ⟨T, hT⟩ := hq
    exact ⟨S ∪ T, fun u => by rw [map_add]; exact support_add.trans (Finset.union_subset_union (hS u) (hT u))⟩
  | mul_X p y hp =>
    obtain ⟨S, hS⟩ := hp
    refine ⟨S + Finset.univ.image (fun j : Fin a => Finsupp.single (y.1, y.2.1, j) 1), fun u => ?_⟩
    rw [map_mul]
    refine (support_mul _ _).trans (Finset.add_subset_add (hS u) ?_)
    simp only [colSub, aeval_X]
    refine support_sum.trans ?_
    intro m hm
    simp only [Finset.mem_biUnion] at hm
    obtain ⟨j, _, hj⟩ := hm
    rw [C_mul_X_eq_monomial] at hj
    have := support_monomial_subset hj
    rw [Finset.mem_singleton] at this
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, this.symm⟩
