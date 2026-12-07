-- Prove2me | Theorems.hex_3d.hex_5d.Thm_GlobalTheory_IndLine_LeviK_blk_unitary
-- name    : GlobalTheory.IndLine.LeviK.blk_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:39:08.537638+00:00
-- url     : https://prove2.me/theorems/3d5da2a8-1eb5-564b-8af6-3339b52564e4
-- title:
--   Levi K: blk unitary
-- statement:
--   The Levi K construction uses the blk unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCompactOpenLift.lean#L53-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCompactOpenLift.lean#L53-L76

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_8f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCompactOpenLift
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine GlobalTheory.IndLine.LeviK

theorem GlobalTheory.IndLine.LeviK.blk_unitary {R : Type} [CommRing R] (c : R →+* R) {a b : ℕ} (ι : Matrix (Fin a) (Fin b) R)
    (Q : Matrix (Fin b) (Fin a) R) (J : Matrix (Fin a) (Fin a) R) (J₁ : Matrix (Fin b) (Fin b) R)
    (h2 : J * ι.map c = Qᵀ * J₁) (h3 : ιᵀ * J = J₁ * Q.map c) (hg : ιᵀ * J * ι.map c = J₁)
    (k : Matrix (Fin b) (Fin b) R) (hk : kᵀ * J₁ * k.map c = J₁) :
    (1 + ι * (k - 1) * Q)ᵀ * J * (1 + ι * (k - 1) * Q).map c = J := by sorry
