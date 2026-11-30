-- Prove2me | Theorems.hex_27.hex_e2.Thm_GlobalTheory_CompanionTheory_CTFin_conj_block_mem_rational_nilradical
-- name    : GlobalTheory.CompanionTheory.CTFin.conj_block_mem_rational_nilradical
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:08:37.212527+00:00
-- url     : https://prove2.me/theorems/27e227a3-dbe4-5c23-8835-ba86f129136b
-- title:
--   CTFin: conj block mem rational nilradical
-- statement:
--   The CTFin construction uses the conj block mem rational nilradical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermLeviParabolicFormula.lean#L187-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermLeviParabolicFormula.lean#L187-L191

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Definitions.hex_e7.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLeviParabolicFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CompanionTheory.CTFin.conj_block_mem_rational_nilradical {a r : ℕ} (b c : Matrix (Fin a) (Fin a) E) {x : BlockIx a r → Ad E}
    (hx : x ∈ ratN E a r) :
    upperRightBlockConj (b.map (algebraMap E (Ad E))) (c.map (algebraMap E (Ad E))) x ∈ ratN E a r := by sorry
