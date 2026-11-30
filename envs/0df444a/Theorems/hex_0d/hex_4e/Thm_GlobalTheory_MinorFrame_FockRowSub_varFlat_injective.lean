-- Prove2me | Theorems.hex_0d.hex_4e.Thm_GlobalTheory_MinorFrame_FockRowSub_varFlat_injective
-- name    : GlobalTheory.MinorFrame.FockRowSub.varFlat_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:52:07.814148+00:00
-- url     : https://prove2.me/theorems/0d4ec601-6036-515f-a8ee-aee3f182ab21
-- title:
--   Fock Row Sub: var Flat injective
-- statement:
--   The Fock Row Sub construction uses the var Flat injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigMatConjTransposeMul.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigMatConjTransposeMul.lean#L22-L27

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_60.hex_11.Def_ReciprocityTheory_DualLattices_ConstantCoeffRowSubst
import Definitions.hex_34.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigMatConjTransposeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.MinorFrame GlobalTheory.MinorFrame.FockRowSub
variable {ι : Type} [Fintype ι] {a d : ℕ}

theorem GlobalTheory.MinorFrame.FockRowSub.varFlat_injective : Function.Injective (varFlat ι d a) := by sorry
