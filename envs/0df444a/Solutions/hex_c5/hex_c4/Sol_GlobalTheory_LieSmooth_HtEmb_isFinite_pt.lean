-- Prove2me | solution 1 for GlobalTheory.LieSmooth.HtEmb.isFinite_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:15:17.840991+00:00
-- url     : https://prove2.me/submissions/d66bc723-3140-4e99-9caa-55dbe1d7a596

import Mathlib
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_b1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBelowPointDecomposition
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp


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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
open GlobalTheory GlobalTheory.LieSmooth GlobalTheory.LieSmooth.HtEmb
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {K : Type} [Field K] [NumberField K] {φ : F →+* K}
  (p : Sp K ⟶ Y.X) (hp : p ≫ Y.str = spMap φ)
include hp
namespace GlobalTheory.LieSmooth.HtEmb
theorem _root_.solution : IsFinite p := by
  letI := φ.toAlgebra
  have : IsScalarTower ℚ F K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have : IsFinite (p ≫ Y.str) := by
    rw [hp]
    exact (IsFinite.SpecMap_iff _).2 this
  exact IsFinite.of_comp p Y.str
end GlobalTheory.LieSmooth.HtEmb
