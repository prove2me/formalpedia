-- Prove2me | solution 1 for GlobalTheory.InterModel.isZero_of_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:50:22.975246+00:00
-- url     : https://prove2.me/submissions/9971aefb-d5ec-4900-bd8f-7f2d6e1a362d

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.InterModel
variable {X Z : Scheme.{0}} {k : Type} [Field k] [Algebra k Γ(X, ⊤)]
variable (k) {ι : Type} [Fintype ι]
namespace GlobalTheory.InterModel
theorem _root_.solution [IsEmpty X] (F : X.Modules) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  ext U x
  have : U = ⊥ := Subsingleton.elim _ _
  subst this
  have : Subsingleton Γ(X, ⊥) := inferInstance
  have := Module.subsingleton Γ(X, ⊥) Γ(F, ⊥)
  exact Subsingleton.elim _ _
end GlobalTheory.InterModel
