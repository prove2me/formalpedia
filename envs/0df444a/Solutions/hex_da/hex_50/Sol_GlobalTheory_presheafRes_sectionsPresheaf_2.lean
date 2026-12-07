-- Prove2me | solution 2 for GlobalTheory.presheafRes_sectionsPresheaf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:06:21.2393+00:00
-- url     : https://prove2.me/submissions/fe3c4051-d50b-4768-b3a5-baf49645489a

import Mathlib
import Definitions.hex_66.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_HdimEqZeroOfSubsingleton
import Definitions.hex_6c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoCechComplexMapPresheafCubeRes
import Definitions.hex_aa.hex_95.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexExactAtOfIsLocalizedModuleRes
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe t v u
noncomputable section
open GlobalTheory
variable {X Y : Scheme.{u}} {ι : Type}
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]
theorem solution (F : X.Modules) {W W' : X.Opens} (h : W' ≤ W) :
    presheafRes (sectionsPresheaf R F) h = sectionsOn.res R F h := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
