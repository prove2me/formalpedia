-- Prove2me | solution 2 for GlobalTheory.T.gluedLattice_selfDual_primitive_meet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:04:59.61981+00:00
-- url     : https://prove2.me/submissions/1e84026a-3dc3-40be-9dd2-f56c7c690cca

import Mathlib
import Definitions.hex_f9.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedLatticeSelfDualPrimitiveMeet
import Mathlib
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatGlueLatIffDual
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedLatticeSelfDualPrimitiveMeetStatement
import Theorems.hex_bc.hex_5f.Thm_GlobalTheory_GlueVecLattice_glueLat_selfDual_prim_cap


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (Y X : HSp D) (ι : X.V →ₗ[D.host.E] Y.V) (z : Y.V), IsLine Y X ι z u → ∀ (L₀ : Lat X) (x₀ : X.V), Submodule.IsLattice D.host.E L₀ → IsGlueVec X u L₀ (vA X x₀) → IsSDIn Y (flatSp Y X ι z) (glueLat Y X ι z u L₀ x₀) ∧ IsPrim Y z (glueLat Y X ι z u L₀ x₀) ∧ capX Y X ι (glueLat Y X ι z u L₀ x₀) = L₀ := by
  first | exact @GlobalTheory.GlueVecLattice.glueLat_selfDual_prim_cap | exact GlobalTheory.GlueVecLattice.glueLat_selfDual_prim_cap | (intros; apply GlobalTheory.GlueVecLattice.glueLat_selfDual_prim_cap <;> assumption)
end _root_.GlobalTheory.T
