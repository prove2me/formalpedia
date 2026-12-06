-- Prove2me | Theorems.hex_46.hex_4b.Thm_P2M_GlobalTheory_MatchCompare_valuation_one__56b21d2dd22c
-- name    : P2M_GlobalTheory_MatchCompare_valuation_one__56b21d2dd22c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:21:14.419638+00:00
-- url     : https://prove2.me/theorems/464ba278-261c-5c86-b876-aadaaf37e67f
-- title:
--   P2 M Global Theory Match Compare valuation one  56b21d2dd22c: P2 M Global Theory Match Compare valuation one  56b21d2dd22c
-- statement:
--   The P2 M Global Theory Match Compare valuation one  56b21d2dd22c construction uses the P2 M Global Theory Match Compare valuation one  56b21d2dd22c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdditiveCharacterOneNe.lean#L62-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdditiveCharacterOneNe.lean#L62-L87

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_8d.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_LocalOrderMatrix
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_8f.hex_97.Def_Formalism_LocalToGlobal_Columns_ChainOneOk
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_88.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdditiveCharacterOneNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.MatchCompare
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
open GlobalTheory.IndefiniteRowSideFullHecke.LocalOrderMatrix
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem P2M_GlobalTheory_MatchCompare_valuation_one__56b21d2dd22c (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) : LocE.vP P q (1 : E) = 0 := by sorry

alias «GlobalTheory».«MatchCompare».«valuation_one₂» := P2M_GlobalTheory_MatchCompare_valuation_one__56b21d2dd22c
