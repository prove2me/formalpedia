-- Prove2me | Theorems.hex_16.hex_92.Thm_GlobalTheory_AnnConjHalf_nsmul_eq_zero_WO
-- name    : GlobalTheory.AnnConjHalf.nsmul_eq_zero_WO
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T05:09:30.294922+00:00
-- url     : https://prove2.me/theorems/169205dd-8dc3-5c15-abb6-5325edd78c61
-- title:
--   Ann Conj Half: nsmul eq zero WO
-- statement:
--   The Ann Conj Half construction uses the nsmul eq zero WO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteQuotientAnnihilatorStandardLatticeConjHalf.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteQuotientAnnihilatorStandardLatticeConjHalf.lean#L56-L67

import Mathlib
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TiedAt
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_db.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsIdemSumConjOfIsIdemSumStatement
import Definitions.hex_d3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNsmulAnnihilatorHalfMemStandardHomStatement
import Definitions.hex_e5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairFiniteAdeleZeroMulPairFiniteAdeleZero
import Definitions.hex_2c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AddSubgroupFiniteQuotOfCommensurable
import Definitions.hex_4d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteRepsHalfStandardHomModNsmul
import Definitions.hex_f9.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteQuotientAnnihilatorStandardLatticeConjHalf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.AdForm GlobalTheory.LocMod
noncomputable section
set_option synthInstance.maxHeartbeats 160000
open GlobalTheory GlobalTheory.AnnConjHalf
variable {D : D7}

theorem GlobalTheory.AnnConjHalf.nsmul_eq_zero_WO (S T : HSp D) {N : ℕ} (hN : 0 < N) (v : WO S T) (h : N • v = 0) : v = 0 := by sorry
