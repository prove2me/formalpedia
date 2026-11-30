-- Prove2me | solution 1 for GlobalTheory.SerSys.Sys.IsOf.charIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:25:37.247315+00:00
-- url     : https://prove2.me/submissions/cb141719-5b5c-4e59-ac08-1fe4f94be8cb

import Mathlib
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Theorems.hex_bb.hex_1c.Thm_GlobalTheory_SerSys_Loc_charIn_pow
import Theorems.hex_43.hex_e0.Thm_GlobalTheory_SerSys_Sys_IsOf_charIn_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
attribute [local instance] GlobalTheory.SerSys.factTypePrime
namespace GlobalTheory.SerSys
namespace Sys.IsOf
theorem _root_.solution {S : Sys g} {L : LabelDatum g} (h : S.IsOf L) {χ : (ZMod g)ˣ →* ℂˣ} {c : ZMod g}
    (hc : IsCharLab L χ c) (b : ℕ) : CharIn S χ b ((X - C c) ^ b) :=
  Loc.charIn_pow S χ ((h.charIn_one hc χ).2 rfl) b
end Sys.IsOf
end GlobalTheory.SerSys
