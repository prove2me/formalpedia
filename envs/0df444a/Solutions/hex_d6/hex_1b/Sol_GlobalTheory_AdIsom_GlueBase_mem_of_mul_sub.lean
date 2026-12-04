-- Prove2me | solution 1 for GlobalTheory.AdIsom.GlueBase.mem_of_mul_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:51:44.911482+00:00
-- url     : https://prove2.me/submissions/253c1238-d1dd-4484-9e72-e237a22154fb

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsGlueBaseDataOfIsAdelicGlueVector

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
open GlobalTheory GlobalTheory.AdIsom GlobalTheory.AdIsom.GlueBase
open GlobalTheory.IdemSupport (cP)
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
namespace GlobalTheory.AdIsom.GlueBase
theorem _root_.solution (S : Subring A) {b h t : A} (hb : b ∈ S) (h1 : b * h ∈ S) (h2 : h - t ∈ S) : b * t ∈ S := by
  have hd := S.sub_mem h1 (S.mul_mem hb h2)
  rwa [mul_sub, sub_sub_cancel] at hd
end GlobalTheory.AdIsom.GlueBase
