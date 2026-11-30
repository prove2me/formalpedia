-- Prove2me | solution 1 for GlobalTheory.DegCnt.FixIdx.gens_of_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:28:09.832821+00:00
-- url     : https://prove2.me/submissions/c4916bd9-3323-4d9e-9642-1b6674eb4da6

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_09.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeQuotientGensAndIntermediateCount
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_5b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairInnerLatticeIndicesAndGeneratorsStatement
import Definitions.hex_3e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefinitePartLatticeDiscriminantEqQuotienStatement
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBound
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.FixIdx
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
namespace GlobalTheory.DegCnt.FixIdx
theorem _root_.solution (A C D : Submodule R V) (hD : A ⊓ C ≤ D) (hDA : D ≤ A) (e : ℕ) (t : Finset V)
    (ht : t.card ≤ e) (h : A ⊔ C = C ⊔ Submodule.span R (t : Set V)) :
    ∃ t' : Finset V, t'.card ≤ e ∧ A = D ⊔ Submodule.span R (t' : Set V) := by
  have h1 : ∀ x : V, ∃ a : V, x ∈ t → a ∈ A ∧ x - a ∈ C := by
    intro x
    by_cases hx : x ∈ t
    · have : x ∈ A ⊔ C := by rw [h]; exact Submodule.mem_sup_right (Submodule.subset_span hx)
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 this
      exact ⟨a, fun _ => ⟨ha, by simpa using hc⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose f hf using h1
  have hsA : Submodule.span R ((t.image f : Finset V) : Set V) ≤ A := by
    rw [Submodule.span_le]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact (hf x hx).1
  refine ⟨t.image f, Finset.card_image_le.trans ht, le_antisymm ?_ (sup_le hDA hsA)⟩
  have h2 : A ≤ C ⊔ Submodule.span R ((t.image f : Finset V) : Set V) := by
    refine le_trans (le_sup_left (b := C)) ?_
    rw [h]
    refine sup_le le_sup_left (Submodule.span_le.2 fun x hx => ?_)
    have : x = (x - f x) + f x := by abel
    rw [SetLike.mem_coe, this]
    exact Submodule.add_mem_sup (hf x hx).2
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem f hx)))
  intro x hx
  obtain ⟨c, hc, s, hs, rfl⟩ := Submodule.mem_sup.1 (h2 hx)
  refine Submodule.add_mem_sup (hD ⟨?_, hc⟩) hs
  simpa using A.sub_mem hx (hsA hs)
end GlobalTheory.DegCnt.FixIdx
