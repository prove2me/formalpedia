-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.exists_generic_perturbation_after_staircase_refinement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:40:28.18301+00:00
-- url     : https://prove2.me/submissions/820f236d-0ae6-481e-aa8f-b29628af0330

import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Theorems.hex_b8.hex_a1.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismSubdivisionMargin_exists_staircase_refinement_coordinateNormMargin
import Theorems.hex_53.hex_f5.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_exists_generic_perturbation


set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open SubdivisionPrismCharts
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin
theorem _root_.solution
    (hp : Nat.Prime p) (N : Nat)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁) :
    ∃ (L : Nat) (m : Real), 0 < m ∧
      Nonempty (Result hp N L H m) := by
  obtain ⟨L, m, hm, hmargin⟩ :=
    exists_staircase_refinement_coordinateNormMargin hp N H
  exact ⟨L, m, hm,
    exists_generic_perturbation hp N L H hm hmargin⟩
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin
