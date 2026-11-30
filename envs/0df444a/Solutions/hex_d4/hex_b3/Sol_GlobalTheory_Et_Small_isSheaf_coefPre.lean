-- Prove2me | solution 1 for GlobalTheory.Et.Small.isSheaf_coefPre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:51:17.37218+00:00
-- url     : https://prove2.me/submissions/bc384a35-99c3-46af-9c11-3daf3c82b420

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
variable (R : Type) [CommRing R]
variable [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.Et.Small
theorem _root_.solution : Presheaf.IsSheaf Scheme.proetaleTopology.{0} (coefPre R) := by
  refine (Presheaf.isSheaf_iff_isSheaf_forget Scheme.proetaleTopology.{0} (coefPre R)
    (forget (ModuleCat.{1} (ULift.{1} R)))).2 ?_
  change Presheaf.IsSheaf _ (continuousMapPresheaf R ⋙ uliftFunctor.{1})
  rw [isSheaf_iff_isSheaf_of_type, Presieve.isSheaf_comp_uliftFunctor_iff, ← isSheaf_iff_isSheaf_of_type]
  exact .of_le Scheme.proetaleTopology_le_fpqcTopology (isSheaf_fpqcTopology_continuousMapPresheaf R)
end GlobalTheory.Et.Small
