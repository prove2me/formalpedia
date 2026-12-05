-- Prove2me | solution 1 for GlobalTheory.T.gluedLattice_prescribed_localComponents
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:25:44.547036+00:00
-- url     : https://prove2.me/submissions/56418bc3-a7b0-470b-ab66-e1b21a4bf7d6

import Mathlib
import Definitions.hex_49.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedLatticePrescribedLocalComponents
import Mathlib
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatGlueLatIffDual
import Definitions.hex_a3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedLatticePrescribedLocalComponentsStatement
import Theorems.hex_3f.hex_6a.Thm_GlobalTheory_GluedCmp_isGlued_glueLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (u : D.what₂.Word) (π : 𝓞 D.host.E) (Y X : HSp D) (ι : X.V →ₗ[D.host.E] Y.V) (z : Y.V), IsLine Y X ι z u → ∀ (L₀ : Lat X) (x₀ : X.V) (f₀ : Pl D.host.E → Fin X.rank → EAf D), Submodule.IsLattice D.host.E L₀ → IsGlueVec X u L₀ (vA X x₀) → (∀ w : Pl D.host.E, π ∈ w.asIdeal → idem w • f₀ w = f₀ w ∧ f₀ w - idem w • vA X x₀ ∈ hat L₀) → IsGlued Y X ι z u π L₀ f₀ (glueLat Y X ι z u L₀ x₀) := by
  first | exact @GlobalTheory.GluedCmp.isGlued_glueLat | exact GlobalTheory.GluedCmp.isGlued_glueLat | (intros; apply GlobalTheory.GluedCmp.isGlued_glueLat <;> assumption)
