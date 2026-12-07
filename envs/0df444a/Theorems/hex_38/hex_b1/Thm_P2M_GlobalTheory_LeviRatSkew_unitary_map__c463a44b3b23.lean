-- Prove2me | Theorems.hex_38.hex_b1.Thm_P2M_GlobalTheory_LeviRatSkew_unitary_map__c463a44b3b23
-- name    : P2M_GlobalTheory_LeviRatSkew_unitary_map__c463a44b3b23
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:19:33.722354+00:00
-- url     : https://prove2.me/theorems/38b174e8-5ac3-557e-99ac-dc2c82ad0887
-- title:
--   P2 M Global Theory Levi Rat Skew unitary map  c463a44b3b23: P2 M Global Theory Levi Rat Skew unitary map  c463a44b3b23
-- statement:
--   The P2 M Global Theory Levi Rat Skew unitary map  c463a44b3b23 construction uses the P2 M Global Theory Levi Rat Skew unitary map  c463a44b3b23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneRestrictedSkew.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneRestrictedSkew.lean#L88-L93

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_5e.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneRestrictedSkew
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviRatSkew
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_LeviRatSkew_unitary_map__c463a44b3b23 (σ : E →ₐ[F] E) {n : ℕ} (A J : Matrix (Fin n) (Fin n) E) (hA : Aᵀ * J * A.map σ = J) :
    (A.map (inclR (F := F) (AF F)))ᵀ * J.map (inclR (F := F) (AF F)) *
      (A.map (inclR (F := F) (AF F))).map (cA σ).toRingHom = J.map (inclR (F := F) (AF F)) := by sorry

alias «GlobalTheory».«LeviRatSkew».«unitary_map'» := P2M_GlobalTheory_LeviRatSkew_unitary_map__c463a44b3b23
