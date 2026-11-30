-- Prove2me | Theorems.hex_10.hex_7d.Thm_UpperTheory_V_FW_cycRep_apply
-- name    : UpperTheory.V.FW.cycRep_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:31:28.661286+00:00
-- url     : https://prove2.me/theorems/107dc0bb-1815-51b6-91c6-9c0c67e7ad59
-- title:
--   FW: cyc Rep apply
-- statement:
--   The FW construction uses the cyc Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/CycRepApply.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/CycRepApply.lean#L21-L24

import Definitions.hex_61.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_TwSingle
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_1e.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_CycRepApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
open UpperTheory UpperTheory.V UpperTheory.V.FW
variable (M : ℕ) [NeZero M] (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {M} ℚ L]

theorem UpperTheory.V.FW.cycRep_apply (t : (ZMod M)ˣ) (x : Cl L) :
    cycRep M L t (Additive.ofMul x) = Additive.ofMul (clA M L t x) := by sorry
