-- Prove2me | Theorems.hex_12.hex_51.Thm_GlobalTheory_Orb_isClosed_charpoly_eq
-- name    : GlobalTheory.Orb.isClosed_charpoly_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:14:03.029413+00:00
-- url     : https://prove2.me/theorems/1251a42c-0905-5ddb-b98b-d349e214e963
-- title:
--   Orb: is Closed charpoly eq
-- statement:
--   The Orb construction uses the is Closed charpoly eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsMulCommutativeCentRealUJ.lean#L129-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsMulCommutativeCentRealUJ.lean#L129-L137

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {A : Type} [CommRing A] {r : ℕ}
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.Orb.isClosed_charpoly_eq [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] (P : A[X]) :
    IsClosed {N : Matrix n n A | N.charpoly = P} := by sorry
