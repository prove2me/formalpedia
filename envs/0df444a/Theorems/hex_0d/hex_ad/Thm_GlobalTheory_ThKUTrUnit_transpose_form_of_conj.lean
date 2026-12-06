-- Prove2me | Theorems.hex_0d.hex_ad.Thm_GlobalTheory_ThKUTrUnit_transpose_form_of_conj
-- name    : GlobalTheory.ThKUTrUnit.transpose_form_of_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:12:44.945191+00:00
-- url     : https://prove2.me/theorems/0dad3db8-2037-539b-8a0f-e1cfdae81c3d
-- title:
--   Th KUTr Unit: transpose form of conj
-- statement:
--   The Th KUTr Unit construction uses the transpose form of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormalFormUnitary.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormalFormUnitary.lean#L23-L34

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_a4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormalFormUnitary
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKUTrUnit
open Matrix

theorem GlobalTheory.ThKUTrUnit.transpose_form_of_conj {n : ℕ} (K g : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hc : c ≠ 0)
    (h : gᴴ * (c • K.map star) * g = c • K.map star) :
    gᵀ * K * g.map star = K := by sorry
