-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.integralHecke_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:32:01.717693+00:00
-- url     : https://prove2.me/submissions/6fb47fde-2a71-4694-8717-d7f2b27e2b5c

import Mathlib
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_ec.hex_86.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedDegree
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "ϖ" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (k : ℕ) (g : GL (Fin n) F) :
    (integralHecke μ k : HeckeAlgebra μ) g = (integralShell F n k).indicator (fun _ => (1 : ℂ)) g :=
  rfl
end GroundTheory.Automorphic.Spherical
