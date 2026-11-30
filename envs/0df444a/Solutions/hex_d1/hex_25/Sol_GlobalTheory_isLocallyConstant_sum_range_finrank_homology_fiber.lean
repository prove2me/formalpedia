-- Prove2me | solution 1 for GlobalTheory.isLocallyConstant_sum_range_finrank_homology_fiber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:21:55.689842+00:00
-- url     : https://prove2.me/submissions/0114755a-325a-462d-89e3-abe107b1e7ab

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_bd.hex_83.Thm_GlobalTheory_isLocallyConstant_sum_finrank_homology_fiber
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open CategoryTheory Limits Semicont
universe v u w
variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
namespace GlobalTheory
theorem _root_.solution
    (K : CochainComplex (ModuleCat.{v} R) ℕ)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)]
    (n : ℕ) (hn : ∀ i, n < i → IsZero (K.X i)) :
    IsLocallyConstant fun p : PrimeSpectrum R => ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
      finrank p.asIdeal.ResidueField
        ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
          _).obj K).homology i) := by
  convert isLocallyConstant_sum_finrank_homology_fiber K (Finset.range (n + 1))
    (fun i hi => hn i (by simpa using hi)) using 4 with p i
  simp [ComplexShape.χ]
end GlobalTheory
