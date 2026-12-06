-- Prove2me | Theorems.hex_11.hex_a7.Thm_GlobalTheory_PlaneSig_gram_col
-- name    : GlobalTheory.PlaneSig.gram_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:35:08.771648+00:00
-- url     : https://prove2.me/theorems/11a712df-4e24-5a4e-b389-8e41ee550f58
-- title:
--   Plane Sig: gram col
-- statement:
--   The Plane Sig construction uses the gram col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHermitianSignatureComplementHyperbolicPlane.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHermitianSignatureComplementHyperbolicPlane.lean#L41-L45

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareThetaTripleExistsSignatureRankSumLt
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
import Definitions.hex_6e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHermitianSignatureComplementHyperbolicPlane
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.PlaneSig
open Matrix

theorem GlobalTheory.PlaneSig.gram_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    (colM x)ᵀ * M * (colM y).map star = Matrix.of fun _ _ => x ⬝ᵥ M *ᵥ star y := by sorry
