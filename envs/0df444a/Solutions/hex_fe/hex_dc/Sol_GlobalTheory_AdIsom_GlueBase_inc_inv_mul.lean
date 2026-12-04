-- Prove2me | solution 1 for GlobalTheory.AdIsom.GlueBase.inc_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:16:28.803398+00:00
-- url     : https://prove2.me/submissions/ab248182-31ff-4b98-9dca-7ea5450beca2

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsGlueBaseDataOfIsAdelicGlueVector
import Theorems.hex_4f.hex_7c.Thm_GlobalTheory_AdIsom_Tu_ne_zero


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
variable {D : D7}
namespace GlobalTheory.AdIsom.GlueBase
theorem _root_.solution (u : D.what₂.Word) : inc D (Tu D u)⁻¹ * inc D (Tu D u) = 1 := by
  rw [← map_mul, inv_mul_cancel₀ (Tu_ne_zero u), map_one]
end GlobalTheory.AdIsom.GlueBase
