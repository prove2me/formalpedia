-- Prove2me | Theorems.hex_34.hex_92.Thm_GlobalTheory_MinorFrame_fockS_rowSub_unitary
-- name    : GlobalTheory.MinorFrame.fockS_rowSub_unitary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:52:36.35889+00:00
-- url     : https://prove2.me/theorems/3492a579-4c96-5446-af02-797b1b5920cf
-- title:
--   Minor Frame: fock S row Sub unitary
-- statement:
--   The Minor Frame construction uses the fock S row Sub unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigMatConjTransposeMul.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigMatConjTransposeMul.lean#L73-L79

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
open GlobalTheory GlobalTheory.MinorFrame
open FockRowSub

theorem GlobalTheory.MinorFrame.fockS_rowSub_unitary {ι : Type} [Fintype ι] (a d : ℕ) (κ : ι → Matrix.unitaryGroup (Fin d) ℂ)
    (P Q : Pol ι d a) :
    Formalism.L2.DIV.fockS (rowSub (fun τ => (κ τ : Matrix (Fin d) (Fin d) ℂ)) P)
      (rowSub (fun τ => (κ τ : Matrix (Fin d) (Fin d) ℂ)) Q) = Formalism.L2.DIV.fockS P Q := by sorry
