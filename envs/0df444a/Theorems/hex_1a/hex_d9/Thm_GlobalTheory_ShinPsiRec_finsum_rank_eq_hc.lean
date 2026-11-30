-- Prove2me | Theorems.hex_1a.hex_d9.Thm_GlobalTheory_ShinPsiRec_finsum_rank_eq_hc
-- name    : GlobalTheory.ShinPsiRec.finsum_rank_eq_hc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:10:20.401792+00:00
-- url     : https://prove2.me/theorems/1ad99b67-164e-5f42-9d34-69c8e3ded5e8
-- title:
--   Shin Psi Rec: finsum rank eq hc
-- statement:
--   The Shin Psi Rec construction uses the finsum rank eq hc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveFunctionCharpolyGLHarishChandraRecursio.lean#L95-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveFunctionCharpolyGLHarishChandraRecursio.lean#L95-L149

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyLinearEqui
import Definitions.hex_e4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ParabolicInductionTrivialPreservesVirtualCharact
import Definitions.hex_ec.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct GlobalTheory.ParabVirt
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ShinPsiRec
variable {F : Type} [Field F]

theorem GlobalTheory.ShinPsiRec.finsum_rank_eq_hc [Finite F] (S : F[X] → ℂ) {a n : ℕ} (ha : a ≤ n) (x : GL (Fin n) F) :
    ∑ᶠ W : {W : Submodule F (Fin n → F) // Module.finrank F W = a}, resPsi S x W.1 =
      hc a (n - a) (psiG S a) (fun _ => 1) n x := by sorry
