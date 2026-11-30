-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism.exists_positive_norm_margin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:50:53.902042+00:00
-- url     : https://prove2.me/submissions/e5ad52d8-3fb9-4d6d-b87a-01239b41bebb

import Definitions.hex_92.hex_b0.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleChartMapOneStep
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_b1.hex_07.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopyPrism
import Theorems.hex_24.hex_3e.Thm_NRR_IsPrimeEquivariant_comp


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollarAssignmentCompose
open AffinePositiveRayBoundary
open CompatibleRefinedChartHomotopy
open SubdivisionPrismCharts
open EquivariantPrismSubdivisionMargin
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism
theorem _root_.solution
    (hp : Nat.Prime p) {N : Nat} {K0 K1 : ChartMap hp N}
    (J : ChartHomotopy hp N K0 K1) :
    ∃ M : Real, 0 < M ∧
      ∀ (q : BasePrismCell hp N) (w : StandardSimplex p),
        M ≤ ‖basePrismValue hp J q w‖ := by
  classical
  let Q := BasePrismCell hp N
  haveI : Nonempty Q := ⟨(RelativeCollarMiddlePrism.defaultTopCell hp N, ⟨0, hp.pos⟩)⟩
  have hmin : ∀ q : Q, ∃ w : StandardSimplex p,
      ∀ v : StandardSimplex p,
        ‖basePrismValue hp J q w‖ ≤ ‖basePrismValue hp J q v‖ := by
    intro q
    obtain ⟨w, hw⟩ := IsCompact.exists_isMinOn
      (isCompact_univ : IsCompact (Set.univ : Set (StandardSimplex p)))
      ⟨Classical.choice inferInstance, Set.mem_univ _⟩
      (continuous_norm.comp
        ((J.continuous_value q.1).comp (continuous_staircasePoint hp q.2))).continuousOn
    exact ⟨w, fun v => hw.2 (Set.mem_univ v)⟩
  let m : Q → Real := fun q =>
    ‖basePrismValue hp J q (Classical.choose (hmin q))‖
  let ms : Finset Real := Finset.univ.image m
  have hms : ms.Nonempty := by
    classical
    exact ⟨m (Classical.choice (inferInstance : Nonempty Q)),
      Finset.mem_image_of_mem m (Finset.mem_univ _)⟩
  refine ⟨ms.min' hms, ?_, ?_⟩
  · have hmem := Finset.min'_mem ms hms
    rcases Finset.mem_image.mp hmem with ⟨q, hq, hqe⟩
    rw [← hqe]
    exact norm_pos_iff.mpr (J.zeroFree q.1 _ _)
  · intro q w
    exact le_trans
      (Finset.min'_le ms (m q)
        (Finset.mem_image_of_mem m (Finset.mem_univ q)))
      ((Classical.choose_spec (hmin q)) w)
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism
