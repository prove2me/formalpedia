-- Prove2me | solution 2 for GroundTheory.Automorphic.GodementSection.toFinite_detI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:26:47.620674+00:00
-- url     : https://prove2.me/submissions/9de77b96-1635-417e-8749-8a42b1e14f97

import Mathlib
import Definitions.hex_10.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GodementSection
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
theorem solution (g : GL (Fin 2) 𝔸[K]) :
    toFinite K (detI g) = Matrix.GeneralLinearGroup.det (AdelicGLn.prodEquiv K 2 g).2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
