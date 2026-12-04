-- Prove2me | Theorems.hex_15.hex_79.Thm_GlobalTheory_QNF_nf_iff_matNF
-- name    : GlobalTheory.QNF.nf_iff_matNF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:47:17.777931+00:00
-- url     : https://prove2.me/theorems/15797c96-6834-51a3-9bb9-de110139ddf7
-- title:
--   QNF: nf iff mat NF
-- statement:
--   The QNF construction uses the nf iff mat NF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ToLinNfMatEqSumNfGen.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ToLinNfMatEqSumNfGen.lean#L77-L85

import Mathlib
import Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IdxMatNF
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_b5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ToLinNfMatEqSumNfGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.QNF
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem GlobalTheory.QNF.nf_iff_matNF : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)), P ∉ Pr.vGs →
    ∀ h : AutY X R j, GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm.NF Pr j P h ↔ GlobalTheory.QNF.MatNF Pr R j P h := by sorry
