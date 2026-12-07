-- Prove2me | Theorems.hex_1c.hex_da.Thm_GlobalTheory_ThK_FiniteLevelDerivatives_toGAd_mem_infPts
-- name    : GlobalTheory.ThK.FiniteLevelDerivatives.toGAd_mem_infPts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:42:42.603355+00:00
-- url     : https://prove2.me/theorems/1cdac5bc-3dd6-5d63-86ee-a048ffe029bf
-- title:
--   Finite Level Derivatives: to GAd mem inf Pts
-- statement:
--   The Finite Level Derivatives construction uses the to GAd mem inf Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompFinEqZeroOfAt.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompFinEqZeroOfAt.lean#L28-L41

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FiniteLevelDerivatives
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.FiniteLevelDerivatives.toGAd_mem_infPts (hσ : ∀ x, σ (σ x) = x) {d : ℕ} (W : Spc F E d) {c : E} (hc : c ≠ 0) {k : UA σ W.J}
    (hk : k ∈ UAt σ W (evI F)) : toGAd hσ W.J hc k ∈ infPts σ (c • W.J.map σ) := by sorry
