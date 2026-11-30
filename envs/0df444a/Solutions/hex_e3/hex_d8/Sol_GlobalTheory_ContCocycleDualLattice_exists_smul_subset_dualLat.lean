-- Prove2me | solution 1 for GlobalTheory.ContCocycleDualLattice.exists_smul_subset_dualLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:13:24.0588+00:00
-- url     : https://prove2.me/submissions/9f70c1e9-cec9-4ed8-a964-178bac2395d5

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_11.hex_81.Def_Formalism_GaloisCohomology_StatementLoc
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_46.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanOfLocalCohomologyShape
import Theorems.hex_16.hex_72.Thm_GlobalTheory_ContCocycleDualLattice_isOpen_dualLat
import Theorems.hex_93.hex_a0.Thm_GlobalTheory_ContCocycleDualLattice_exists_smul_mem_dualLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open GlobalTheory GlobalTheory.ContCocycleDualLattice
universe u
variable {O G VT VT' : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
    [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
    [Group G] [TopologicalSpace G]
    [AddCommGroup VT] [Module O VT] [TopologicalSpace VT] [IsTopologicalAddGroup VT]
    [ContinuousSMul O VT]
    [AddCommGroup VT'] [Module O VT'] [TopologicalSpace VT'] [IsTopologicalAddGroup VT']
    [ContinuousSMul O VT'] (D : LatData O G VT VT')
namespace GlobalTheory.ContCocycleDualLattice
theorem _root_.solution (hO : IsOpen (Set.range (algebraMap O (FractionRing O))))
    (hT : D.T.FG) {S : Set VT'} (hS : IsCompact S) : ∃ c : O, c ≠ 0 ∧ ∀ f ∈ S, c • f ∈ D.T' := by
  classical
  choose c hc0 hc using exists_smul_mem_dualLat D hT
  have hopen : IsOpen (D.T' : Set VT') := isOpen_dualLat D hO hT
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun v => (fun w : VT' => c v • w) ⁻¹' (D.T' : Set VT'))
    (fun v => hopen.preimage (continuous_const_smul (c v))) (fun f _ => Set.mem_iUnion.2 ⟨f, hc f⟩)
  refine ⟨∏ v ∈ t, c v, Finset.prod_ne_zero_iff.2 fun v _ => hc0 v, fun f hf => ?_⟩
  obtain ⟨v, hv, hfv⟩ := Set.mem_iUnion₂.1 (ht hf)
  rw [← Finset.mul_prod_erase t c hv, mul_comm, mul_smul]
  exact D.T'.smul_mem _ hfv
end GlobalTheory.ContCocycleDualLattice
