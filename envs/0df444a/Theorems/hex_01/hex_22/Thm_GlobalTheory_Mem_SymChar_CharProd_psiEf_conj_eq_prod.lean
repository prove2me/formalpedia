-- Prove2me | Theorems.hex_01.hex_22.Thm_GlobalTheory_Mem_SymChar_CharProd_psiEf_conj_eq_prod
-- name    : GlobalTheory.Mem.SymChar.CharProd.psiEf_conj_eq_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:47:17.168271+00:00
-- url     : https://prove2.me/theorems/0122b563-9695-5ea5-9828-0f8e68c36738
-- title:
--   Char Prod: psi Ef conj eq prod
-- statement:
--   The Char Prod construction uses the psi Ef conj eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteAddCharConjEqProdPlaceResidueChars.lean#L57-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteAddCharConjEqProdPlaceResidueChars.lean#L57-L131

import Mathlib
import Definitions.hex_3f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OtherInstanceCharacterEqPsiSymmetricArgument
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntTraceModEqSumResiduesSplitPrimeStatement
import Definitions.hex_a5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlacesOverTypePrimeChosenAndConjStatement
import Definitions.hex_b3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemPrimeOfInclEMemPlaceIdealIntegralAdelicSpanStatement
import Definitions.hex_a4.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegerLiftModNatIntegralAdeleTensorStatement
import Definitions.hex_4b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpDivMulEqStdAddCharMulOfCoprimeStatement
import Definitions.hex_76.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarFiniteAddCharDivNatEqExpTraceStatement
import Definitions.hex_23.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAddCharConjEqProdPlaceResidueChars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SymChar GlobalTheory.Mem.SymChar.CharProd
open Classical

theorem GlobalTheory.Mem.SymChar.CharProd.psiEf_conj_eq_prod : ∀ (D : D7) (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), (∀ x : X.B.I.E, HEq (X.ιE x) x) → (∀ kv : (Σ k : Fin 2, D.nd.PlG k), ((D.host.g kv.1 : ℕ) : 𝓞 D.host.E) ∈ (D.naut.plGw kv.1 kv.2).asIdeal) → ∃ ψ' : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ, (∀ kv, ψ' kv ≠ 1) ∧ ∀ (s : X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F) (t u : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), ZMod (D.host.g kv.1)), (∀ kv, GlobalTheory.Mem.SymChar.ModW X (D.naut.plGw kv.1 kv.2) s (t kv)) → (∀ kv, GlobalTheory.Mem.SymChar.ModW X (D.naut.plGw kv.1 kv.2) (sigA X.B.I s) (u kv)) → star (X.psiEf (divN X.B.I X.B.g s)) = ∏ kv, ψ' kv (t kv + u kv) := by sorry
