-- Prove2me | solution 1 for GlobalTheory.PosDom.exists_formBoundedBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:20:24.607889+00:00
-- url     : https://prove2.me/submissions/45181e6c-d953-4644-b372-a39fc723f559

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_d8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialsBoundedByPositive
import Theorems.hex_dd.hex_44.Thm_GlobalTheory_PosDom_isPotential_rsmul_real
import Theorems.hex_fd.hex_18.Thm_GlobalTheory_PosDom_exists_forall_isPsh_rsmul_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PosDom
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.PosDom
theorem _root_.solution (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (At : FinHolAtlas e X) (α : LocPot X) (m : ℕ) (Λ : Fin m → LocPot X) (hα : IsPotential At α)
    (hpos : IsPosPot At α) (hΛ : ∀ i, IsPotential At (Λ i)) :
    ∃ K : Fin m → ℝ, ∀ i, 0 ≤ K i ∧ GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions.FormBoundedBy At α (Λ i) (K i) := by
  choose a ha using fun i => exists_forall_isPsh_rsmul_add At α (Λ i) hα hpos (hΛ i)
  choose b hb using fun i =>
    exists_forall_isPsh_rsmul_add At α ((Λ i).rsmul (-1)) hα hpos (isPotential_rsmul_real (hΛ i) (-1))
  exact ⟨fun i => max 0 (max (a i) (b i)), fun i => ⟨le_max_left _ _,
    ha i _ ((le_max_left _ _).trans (le_max_right _ _)), hb i _ ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
end GlobalTheory.PosDom
