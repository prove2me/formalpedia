-- Prove2me | Theorems.hex_28.hex_65.Thm_GlobalTheory_WeilDirBound_norm_entry_le_opNorm
-- name    : GlobalTheory.WeilDirBound.norm_entry_le_opNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:54:30.032657+00:00
-- url     : https://prove2.me/theorems/2865dbef-0237-5788-b4fa-9951a3aefff1
-- title:
--   Weil Dir Bound: norm entry le op Norm
-- statement:
--   The Weil Dir Bound construction uses the norm entry le op Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchBoundUnitaryAction.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchBoundUnitaryAction.lean#L16-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchAt
import Definitions.hex_5c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundUnitaryAction
import Theorems.hex_4f.hex_91.Thm_GlobalTheory_SmoothForms_NormInf_norm_entry_le_opNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.WeilDirBound
open GlobalTheory.AdelicU

theorem GlobalTheory.WeilDirBound.norm_entry_le_opNorm {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) (i k : m) :
    ‖A i k‖ ≤ (opNorm A : ℝ) := by sorry
