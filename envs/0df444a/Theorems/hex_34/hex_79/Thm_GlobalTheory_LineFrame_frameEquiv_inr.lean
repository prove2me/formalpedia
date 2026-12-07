-- Prove2me | Theorems.hex_34.hex_79.Thm_GlobalTheory_LineFrame_frameEquiv_inr
-- name    : GlobalTheory.LineFrame.frameEquiv_inr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:46:48.250646+00:00
-- url     : https://prove2.me/theorems/3479ccb9-276c-5c6a-a23c-eb90b839240c
-- title:
--   Line Frame: frame Equiv inr
-- statement:
--   The Line Frame construction uses the frame Equiv inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocIdeleEqIdl.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocIdeleEqIdl.lean#L41-L42

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Definitions.hex_ca.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceEmbeddingExists
import Definitions.hex_aa.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterNormOneUnit
import Definitions.hex_15.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIdeleEqIdl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
noncomputable section
open GlobalTheory GlobalTheory.LineFrame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LineFrame.frameEquiv_inr {N m : ℕ} (hr : N = m + 2) (i : Fin 1) : ((frameEquiv hr (.inr (.inr i))) : ℕ) = m + 1 := by sorry
