-- Prove2me | Theorems.hex_07.hex_ce.Thm_GlobalTheory_CompanionTheory_OrbInv_twConj_ratCent
-- name    : GlobalTheory.CompanionTheory.OrbInv.twConj_ratCent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:39:04.146481+00:00
-- url     : https://prove2.me/theorems/07ce8f04-e9ae-52fc-ac2b-0a5d02e566fc
-- title:
--   Orb Inv: tw Conj rat Cent
-- statement:
--   The Orb Inv construction uses the tw Conj rat Cent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemRatCentTwConj.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemRatCentTwConj.lean#L51-L56

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_d7.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRatCentTwConj
import Theorems.hex_84.hex_2a.Thm_PositivityTheory_Rg_Tf_Loc_mem_twCent
import Theorems.hex_de.hex_af.Thm_PositivityTheory_Rg_Tf_Loc_twConj_mul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (quotIntegral IsQuotNormaliser twConj twConj_mul_left mem_twCent)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbInv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.OrbInv.twConj_ratCent (d : GL (Fin n) E) {h : GA E n} (hh : h ∈ ratCent d) (x : GA E n) :
    twConj (thetaA E n) (h * x) (ratGL E n d) = twConj (thetaA E n) x (ratGL E n d) := by sorry
