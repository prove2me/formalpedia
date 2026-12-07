-- Prove2me | solution 2 for GlobalTheory.KS.DerMorK.deformHom_base
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:46.945027+00:00
-- url     : https://prove2.me/submissions/599a8ed1-7ff5-4be4-96ff-9ac5fb51c1d0

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomOfDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.DerMorK
variable {Z X : Scheme.{0}} (g : Z ⟶ X) (ψ : ∀ W : X.Opens, Γ(X, W) →+* Γ(Z, g ⁻¹ᵁ W))
  (hnat : ∀ (W W' : X.Opens) (h : W' ≤ W) (f : Γ(X, W)),
    ψ W' (resG X h f) = resG Z (g.preimage_mono h) (ψ W f))
theorem solution (hnil) : (deformHom g ψ hnat hnil).base = g.base := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
