-- Prove2me | Theorems.hex_11.hex_7f.Thm_GlobalTheory_FinPl_LatMem_compInf_eq_zero
-- name    : GlobalTheory.FinPl.LatMem.compInf_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T20:59:21.736966+00:00
-- url     : https://prove2.me/theorems/117f09be-7d1a-5fa4-8c64-fa7309c5dbfc
-- title:
--   Lat Mem: comp Inf eq zero
-- statement:
--   The Lat Mem construction uses the comp Inf eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemHomLatticeCompletionIffSupportedMaps.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemHomLatticeCompletionIffSupportedMaps.lean#L49-L54

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl Matrix
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 160000
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LatMem
variable {D : D7}

theorem GlobalTheory.FinPl.LatMem.compInf_eq_zero {a : AE D} (h : infPart D a = 0) (w : NumberField.InfinitePlace D.host.F) :
    GlobalTheory.AdelicU.compInf D.host.F D.host.E w a = 0 := by sorry
