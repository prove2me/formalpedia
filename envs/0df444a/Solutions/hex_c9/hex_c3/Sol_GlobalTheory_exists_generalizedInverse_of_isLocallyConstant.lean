-- Prove2me | solution 1 for GlobalTheory.exists_generalizedInverse_of_isLocallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:28:06.257743+00:00
-- url     : https://prove2.me/submissions/0825cf3b-acf0-4a3e-8b99-4b869abec84b

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_f4.hex_a0.Thm_GlobalTheory_Semicont_exists_comp_comp_eq_of_projective
import Theorems.hex_95.hex_53.Thm_GlobalTheory_Semicont_projective_coker_of_isLocallyConstant
import Theorems.hex_4e.hex_15.Thm_GlobalTheory_Semicont_nonempty_homology_map_extendScalars_equiv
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
theorem _root_.solution [IsReduced R]
    (K : HomologicalComplex (ModuleCat.{v} R) c)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)] (i : ι)
    (h : IsLocallyConstant fun p : PrimeSpectrum R => finrank p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        c).obj K).homology i)) :
    (∃ u : K.X i ⟶ K.X (c.prev i),
      K.d (c.prev i) i ≫ u ≫ K.d (c.prev i) i = K.d (c.prev i) i) ∧
    ∃ s : K.X (c.next i) ⟶ K.X i, K.d i (c.next i) ≫ s ≫ K.d i (c.next i) = K.d i (c.next i) := by
  obtain ⟨h1, h2⟩ := projective_coker_of_isLocallyConstant (K.d (c.prev i) i).hom
    (K.d i (c.next i)).hom (congrArg ModuleCat.Hom.hom (K.sc i).zero) (by
      convert h using 2 with p
      exact (nonempty_homology_map_extendScalars_equiv _ (K.sc i)).elim fun e => e.finrank_eq.symm)
  obtain ⟨u, hu⟩ := exists_comp_comp_eq_of_projective (K.d (c.prev i) i).hom
  obtain ⟨s, hs⟩ := exists_comp_comp_eq_of_projective (K.d i (c.next i)).hom
  exact ⟨⟨ModuleCat.ofHom u, ModuleCat.hom_ext hu⟩, ModuleCat.ofHom s, ModuleCat.hom_ext hs⟩
end GlobalTheory
