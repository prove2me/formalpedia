-- Prove2me | Theorems.hex_25.hex_53.Thm_GlobalTheory_AnnConjHalf_half_nsmul
-- name    : GlobalTheory.AnnConjHalf.half_nsmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T05:11:51.012644+00:00
-- url     : https://prove2.me/theorems/25539c42-4b57-561c-aa2a-9b128c508b75
-- title:
--   Ann Conj Half: half nsmul
-- statement:
--   The Ann Conj Half construction uses the half nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteQuotientAnnihilatorStandardLatticeConjHalf.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteQuotientAnnihilatorStandardLatticeConjHalf.lean#L53-L54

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

theorem GlobalTheory.AnnConjHalf.half_nsmul {m n : ℕ} {f : AE D} {u : Mx D m n} (hu : IsHalf f u) (N : ℕ) : IsHalf f (N • u) := by sorry
