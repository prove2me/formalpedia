-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.infEmb_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:42:10.405607+00:00
-- url     : https://prove2.me/submissions/84d3fe6c-1135-4e46-b349-fc299b2b0c39

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
import Theorems.hex_d2.hex_d0.Thm_GroundTheory_Automorphic_AutomorphicForm_infEmb_mul_finEmb
import Theorems.hex_19.hex_cb.Thm_GroundTheory_Automorphic_AutomorphicForm_infEmb_mul_finEmb_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (g : AdelicGLn.AdelicGL K n) (X : archGroup K n) :
    infEmb K n X * g = g * infEmb K n ((archPt g)⁻¹ * X * archPt g) := by
  have hg : infEmb K n (archPt g) * finEmb K n (AdelicGLn.prodEquiv K n g).2 = g :=
    infEmb_mul_finEmb g
  set a := archPt g
  set f := (AdelicGLn.prodEquiv K n g).2
  rw [← hg, mul_assoc (infEmb K n a) (finEmb K n f), ← infEmb_mul_finEmb_comm, ← mul_assoc,
    ← map_mul, ← mul_assoc, ← map_mul, show a * (a⁻¹ * X * a) = X * a by group]
end GroundTheory.Automorphic.FourierWhittaker
