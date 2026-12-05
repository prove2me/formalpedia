-- Prove2me | solution 1 for GlobalTheory.AdIsom.SelfDualGlue.vA_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:56:31.266221+00:00
-- url     : https://prove2.me/submissions/149c361a-d2b1-4375-841d-bdd8c6ce18cd

import Mathlib
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatGlueLatIffDual
import Definitions.hex_17.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAdelicGlueVectorOfSelfDualPrimitive
import Theorems.hex_3c.hex_c3.Thm_GlobalTheory_AdIsom_mA_mulVec_vA
import Theorems.hex_6f.hex_14.Thm_GlobalTheory_AdIsom_vA_add
import Theorems.hex_c6.hex_d8.Thm_GlobalTheory_AdIsom_vA_smul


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
open GlobalTheory GlobalTheory.AdIsom GlobalTheory.AdIsom.SelfDualGlue
variable {D : D7} {u : D.what₂.Word} {Y X : HSp D} {ι : X.V →ₗ[D.host.E] Y.V} {z : Y.V}
namespace GlobalTheory.AdIsom.SelfDualGlue
theorem _root_.solution (x : X.V) (a : D.host.E) : vA Y (ι x + a • z) = mA Y X ι *ᵥ vA X x + inc D a • vA Y z := by
  rw [vA_add, vA_smul, mA_mulVec_vA]
end GlobalTheory.AdIsom.SelfDualGlue
