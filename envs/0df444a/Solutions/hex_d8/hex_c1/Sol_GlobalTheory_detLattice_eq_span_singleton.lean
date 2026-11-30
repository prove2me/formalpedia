-- Prove2me | solution 1 for GlobalTheory.detLattice_eq_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:34:12.063813+00:00
-- url     : https://prove2.me/submissions/6974534e-da3f-4415-889f-91bd49b6b238

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenProjectionQuotientLatticeStatement
import Definitions.hex_99.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpanningImageLatticeStatement
import Definitions.hex_48.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerSpanOfLatticeStatement
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerTopFinrankOneStatement
import Definitions.hex_2b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneLatticeSpanSingletonStatement
import Definitions.hex_0f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantLatticePrincipal
import Theorems.hex_34.hex_fc.Thm_GlobalTheory_T_eigen_projection_quotient_lattice
import Theorems.hex_d6.hex_21.Thm_GlobalTheory_T_exists_spanning_image_lattice
import Theorems.hex_62.hex_5a.Thm_GlobalTheory_T_exteriorPower_span_of_lattice
import Theorems.hex_b8.hex_25.Thm_GlobalTheory_T_exteriorPower_top_finrank_one
import Theorems.hex_f7.hex_db.Thm_GlobalTheory_T_rank_one_lattice_span_singleton


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h N : ℕ), v.Integers O → ∀ (ρ : Λ → Matrix (Fin h) (Fin h) O) (τ : Λ →+* O), iSupIndep (fun σ : Λ →+* O => eig C ρ σ) → (⨆ σ : Λ →+* O, eig C ρ σ) = ⊤ → Module.finrank C (eig C ρ τ) = N → Module.finrank C (detLine C ρ τ N) = 1 ∧ ∃ w : detLine C ρ τ N, w ≠ 0 ∧ detLattice C ρ τ N = Submodule.span O {w} := by
  intro C _ v O _ _ Λ _ h N hv ρ τ hind htop hN
  obtain ⟨π, hπ, -, hq⟩ := GlobalTheory.T.eigen_projection_quotient_lattice C O Λ h ρ τ hind htop
  have hsurj : Function.Surjective π := fun x => ⟨x, hπ x⟩
  obtain ⟨g, hgC, hgO⟩ := GlobalTheory.T.exists_spanning_image_lattice C O (eig C ρ τ) h π hsurj
  have hq' : quotLattice C ρ τ = (Submodule.span O (Set.range g) : Set (eig C ρ τ)) := by
    rw [hq, hgO]
  obtain ⟨hrank, s, hs⟩ := GlobalTheory.T.exteriorPower_top_finrank_one C (eig C ρ τ) h N g hgC hN
  have hspan : detLattice C ρ τ N =
      Submodule.span O (Set.range (fun s : Fin N → Fin h => exteriorPower.ιMulti C N (g ∘ s))) := by
    unfold detLattice
    rw [hq']
    exact GlobalTheory.T.exteriorPower_span_of_lattice C O (eig C ρ τ) h N g
  refine ⟨hrank, ?_⟩
  obtain ⟨w, hw, hwspan⟩ := GlobalTheory.T.rank_one_lattice_span_singleton C v O (⋀[C]^N (eig C ρ τ)) (Fin N → Fin h)
    (fun s : Fin N → Fin h => exteriorPower.ιMulti C N (g ∘ s)) hv hrank ⟨s, hs⟩
  exact ⟨w, hw, hspan.trans hwspan⟩
end GlobalTheory
