-- Prove2me | Theorems.hex_21.hex_24.Thm_GlobalTheory_ThK_FixIsoAct_sq_smul_left
-- name    : GlobalTheory.ThK.FixIsoAct.sq_smul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:19:09.894709+00:00
-- url     : https://prove2.me/theorems/2124e192-d2a7-563b-9db6-d9aa44790264
-- title:
--   Fix Iso Act: sq smul left
-- statement:
--   The Fix Iso Act construction uses the sq smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneEisensteinConstantTerm.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneEisensteinConstantTerm.lean#L30-L32

import Mathlib
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_27.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneEisensteinConstantTerm
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_3d.hex_12.Thm_GlobalTheory_ThetaLine_sq_smul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open Matrix
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FixIsoAct
variable {A : Type} [CommRing A] (c : A →+* A)

theorem GlobalTheory.ThK.FixIsoAct.sq_smul_left {n : ℕ} (J : Matrix (Fin n) (Fin n) A) (a : A) (p q : Fin n → A) :
    sq c J (a • p) q = a * sq c J p q := by sorry
