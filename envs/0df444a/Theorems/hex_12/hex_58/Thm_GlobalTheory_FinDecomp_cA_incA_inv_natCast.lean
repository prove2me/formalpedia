-- Prove2me | Theorems.hex_12.hex_58.Thm_GlobalTheory_FinDecomp_cA_incA_inv_natCast
-- name    : GlobalTheory.FinDecomp.cA_incA_inv_natCast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:34:16.717575+00:00
-- url     : https://prove2.me/theorems/12581095-ace6-5587-ba48-884ebb796887
-- title:
--   Fin Decomp: c A inc A inv nat Cast
-- statement:
--   The Fin Decomp construction uses the c A inc A inv nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplOInvSmulNsmul.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplOInvSmulNsmul.lean#L13-L14

import Mathlib
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubMemOfMkEq
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_76.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplOInvSmulNsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum NumberField GlobalTheory.FinDecomp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinDecomp
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.FinDecomp.cA_incA_inv_natCast (m : ℕ) : cA D (incA D ((m : D.host.E)⁻¹)) = incA D ((m : D.host.E)⁻¹) := by sorry
