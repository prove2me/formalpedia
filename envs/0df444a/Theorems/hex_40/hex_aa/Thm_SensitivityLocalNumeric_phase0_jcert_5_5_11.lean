-- Prove2me | Theorems.hex_40.hex_aa.Thm_SensitivityLocalNumeric_phase0_jcert_5_5_11
-- name    : SensitivityLocalNumeric.phase0_jcert_5_5_11
-- status  : Proved
-- author  : @yousofy
-- created : 2026-11-24T15:48:57.665949+00:00
-- url     : https://prove2.me/theorems/40aafc88-5977-4636-a094-76a1fec09c35
-- title:
--   Unary joint-event certificate at ranks $(5,5,11)$
-- statement:
--   Fix the rank triple $(c,x,n)=(5,5,11)$ for the unary Paley recipe. Let $v$ be the checkpoint input bounds, $w$ the first image profile, $P=P_0(x,n)$ the stored promotion bound, and $J=J_0(c,x,n)$ the stored joint bound. All three components of the joint certificate hold:
--
--   $$Q_{\rm cost}(5,5,11;P,J)=Q_{\rm interval}(5,5,11)=Q_{\rm cold}(5,5,11)=\mathrm{true}.$$
--
--   The cost check establishes either $M_w(c,x)+P\le J$, or $M_w(c,x)\le J$ together with a bound of $J$ on every relevant enumerated joint-event fee. The interval check covers all affected own and guard transitions, and the cold-endpoint check places the empty-guard cutoff above the required soft threshold. These are the finite obligations used to transport joint-event bounds through the unary stage.
-- source:
--   Formalization for https://prove2.me/campaigns/block-sensitivity-vs-sensitivity; task source lean/Solutions/LocalNumericChecks/Phase0J01.lean lines 12–13; SHA256 a2c02782a7d50d40fcb725f0ca57de4cf88769537f02ebca44e444c0ac04173f; original campaign checkpoint SHA256 ed463039fb45e15e0e62a99e149dc811ac44ae8f790a5ae03ea5a7501f0639df.

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_41.hex_9f.Def_Sensitivity214439_Phase0_Solutions_LocalNumericCertificatesCore
import Definitions.hex_0a.hex_5e.Def_Sensitivity214439_Phase0_Solutions_LocalNumericData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Range

namespace SensitivityLocalNumeric
end SensitivityLocalNumeric


open SensitivityLocalNumeric
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

theorem SensitivityLocalNumeric.phase0_jcert_5_5_11 :
    JointCertified phase0 input0 SensitivityLiteralRay.image0Data 5 5 11 (p0 5 11) (j0 5 5 11) := by sorry
