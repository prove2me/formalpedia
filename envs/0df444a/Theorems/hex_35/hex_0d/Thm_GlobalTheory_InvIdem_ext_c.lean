-- Prove2me | Theorems.hex_35.hex_0d.Thm_GlobalTheory_InvIdem_ext_c
-- name    : GlobalTheory.InvIdem.ext_c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:51:38.39075+00:00
-- url     : https://prove2.me/theorems/350d358a-f9bd-4bc6-8b43-9d655647e713
-- title:
--   Inv Idem: ext c
-- statement:
--   The Inv Idem construction uses the ext c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAtInvS.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAtInvS.lean#L31-L32

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_cd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtInvS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
noncomputable section
open scoped RestrictedProduct
open GlobalTheory GlobalTheory.InvIdem
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.InvIdem.ext_c {a b : AF F} (h1 : ∀ w, ci w a = ci w b) (h2 : ∀ v, cf v a = cf v b) : a = b := by sorry
