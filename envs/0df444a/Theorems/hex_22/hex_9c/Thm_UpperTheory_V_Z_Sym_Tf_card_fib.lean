-- Prove2me | Theorems.hex_22.hex_9c.Thm_UpperTheory_V_Z_Sym_Tf_card_fib
-- name    : UpperTheory.V.Z.Sym.Tf.card_fib
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:10:01.755533+00:00
-- url     : https://prove2.me/theorems/229c317c-3d0c-570a-868a-1b34e793a005
-- title:
--   Tf: card fib
-- statement:
--   The Tf construction uses the card fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/TraceFormulaEigenvalues/TraceBlocks.lean#L63-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/TraceFormulaEigenvalues/TraceBlocks.lean#L63-L133

import Definitions.hex_5b.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_IsGenEig
import Definitions.hex_24.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Tf
variable {Γ Y V : Type} [Group Γ] [MulAction Γ Y] [AddCommGroup V] [Module ℂ V]

theorem UpperTheory.V.Z.Sym.Tf.card_fib (H : Subgroup Γ) (b : orbitRel.Quotient H Y) :
    Nat.card {a : orbitRel.Quotient Γ Y × (Γ ⧸ H) // (Quotient.mk'' (a.2.out⁻¹ • a.1.out) : orbitRel.Quotient H Y) = b} =
      H.relIndex (stabilizer Γ b.out) := by sorry
