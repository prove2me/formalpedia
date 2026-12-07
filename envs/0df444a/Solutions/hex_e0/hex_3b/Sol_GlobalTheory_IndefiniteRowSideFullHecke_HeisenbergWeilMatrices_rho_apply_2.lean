-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.rho_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:49:36.296826+00:00
-- url     : https://prove2.me/submissions/f3dd078b-ecf9-4ee3-9646-77a72d250918

import Mathlib
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_29.hex_a1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WeilIdempotents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution {A B : HSp D} (ψ : AddChar (AF D.host.F) ℂ) (u : WA A B) (f : WA A B → ℂ) (w : WA A B) :
    rho ψ u f w = (ψ (hsymp w u) : ℂ) * f (w + u) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
