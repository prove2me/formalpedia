-- Prove2me | Theorems.hex_20.hex_54.Thm_GlobalTheory_CompanionTheory_OrbInv_thetaA_ratGL
-- name    : GlobalTheory.CompanionTheory.OrbInv.thetaA_ratGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:33:21.902496+00:00
-- url     : https://prove2.me/theorems/20543ce1-f997-5992-90db-f5fad65ed333
-- title:
--   Orb Inv: theta A rat GL
-- statement:
--   The Orb Inv construction uses the theta A rat GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemRatCentTwConj.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemRatCentTwConj.lean#L14-L19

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

theorem GlobalTheory.CompanionTheory.OrbInv.thetaA_ratGL (g : GL (Fin n) E) : thetaA E n (ratGL E n g) = ratGL E n (thetaE E n g) := by sorry
