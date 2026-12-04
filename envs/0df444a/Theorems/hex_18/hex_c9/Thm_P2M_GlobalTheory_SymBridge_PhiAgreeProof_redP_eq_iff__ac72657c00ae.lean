-- Prove2me | Theorems.hex_18.hex_c9.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_redP_eq_iff__ac72657c00ae
-- name    : P2M_GlobalTheory_SymBridge_PhiAgreeProof_redP_eq_iff__ac72657c00ae
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:51:02.325589+00:00
-- url     : https://prove2.me/theorems/18c930f3-246b-5f1f-ad37-659f28360518
-- title:
--   P2 M Global Theory Sym Bridge Phi Agree Proof red P eq iff  ac72657c00ae: P2 M Global Theory Sym Bridge Phi Agree Proof red P eq iff  ac72657c00ae
-- statement:
--   The P2 M Global Theory Sym Bridge Phi Agree Proof red P eq iff  ac72657c00ae construction uses the P2 M Global Theory Sym Bridge Phi Agree Proof red P eq iff  ac72657c00ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelTestFunctionsAgreeRationalPoints.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelTestFunctionsAgreeRationalPoints.lean#L49-L55

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_a2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionChainLatticeEntriesAgreeStatement
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_23.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainPatternIteratedStatement
import Definitions.hex_f9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedFormStatement
import Definitions.hex_c2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedLevelPatternToFramePlacesStatement
import Definitions.hex_8a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedLevelPatternOfFramePlacesStatement
import Definitions.hex_9a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelCharacterByResidueCharacterStatement
import Definitions.hex_84.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelTestFunctionsAgreeRationalPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.PhiAgreeProof
variable {E : Type} [Field E] [NumberField E]

theorem P2M_GlobalTheory_SymBridge_PhiAgreeProof_redP_eq_iff__ac72657c00ae {P : HeightOneSpectrum (𝓞 E)} {a b : E} (ha : IntAt P a) (hb : IntAt P b) :
    redP P (a - b) = 0 ↔ redP P a = redP P b := by sorry

alias «GlobalTheory».«SymBridge».«PhiAgreeProof».«redP_eq_iff'» := P2M_GlobalTheory_SymBridge_PhiAgreeProof_redP_eq_iff__ac72657c00ae
