-- Prove2me | Theorems.hex_19.hex_06.Thm_GlobalTheory_WH_PullCoc_deRhamPullbackAlongSecondMap_smul_iotaMulti_kaehlerD
-- name    : GlobalTheory.WH.PullCoc.deRhamPullbackAlongSecondMap_smul_iotaMulti_kaehlerD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:51:19.233485+00:00
-- url     : https://prove2.me/theorems/190615a9-35a4-5a02-9e68-e4aad0f0051d
-- title:
--   Pull Coc: de Rham Pullback Along Second Map smul iota Multi kaehler D
-- statement:
--   The Pull Coc construction uses the de Rham Pullback Along Second Map smul iota Multi kaehler D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L83-L88

import Mathlib
import Definitions.hex_1d.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCanFam
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.WH GlobalTheory.PD GlobalTheory.W1 GlobalTheory.CechDR KaehlerDifferential
open scoped TensorProduct
open GlobalTheory GlobalTheory.WH GlobalTheory.WH.PullCoc
variable {K K' : Type} [Field K] [Field K'] [Algebra ℂ K] [Algebra ℂ K']

theorem GlobalTheory.WH.PullCoc.deRhamPullbackAlongSecondMap_smul_iotaMulti_kaehlerD (j2 : K →ₐ[ℂ] K') (b : K) (q : ℕ) (v : Fin q → K) :
    pr2L j2 (b • ExteriorAlgebra.ιMulti K q fun j => D ℂ K (v j)) =
      j2 b • ExteriorAlgebra.ιMulti K' q fun j => D ℂ K' (j2 (v j)) := by sorry
