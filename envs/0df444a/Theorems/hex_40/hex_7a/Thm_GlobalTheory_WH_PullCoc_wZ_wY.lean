-- Prove2me | Theorems.hex_40.hex_7a.Thm_GlobalTheory_WH_PullCoc_wZ_wY
-- name    : GlobalTheory.WH.PullCoc.wZ_wY
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:49:10.458953+00:00
-- url     : https://prove2.me/theorems/407a3def-7824-5f7a-b5d7-cedd76eaac1e
-- title:
--   Pull Coc: w Z w Y
-- statement:
--   The Pull Coc construction uses the w Z w Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L276-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L276-L286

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
variable {F K K' : Type} [Field F] [Field K] [Field K'] [Algebra ℂ F] [Algebra ℂ K] [Algebra ℂ K'] [Algebra F K]
  [IsScalarTower ℂ F K] [Algebra K K'] [IsScalarTower ℂ K K'] [Algebra F K'] [IsScalarTower F K K'] [IsScalarTower ℂ F K']
  {d : ℕ} (x : Fin (d + 1) → F)

theorem GlobalTheory.WH.PullCoc.wZ_wY (j2 : K →ₐ[ℂ] K') {κ : Type} (z : κ → K ⊗[ℂ] K) (t : (Fin (d + 1) ⊕ₗ Fin (d + 1)) ⊕ₗ κ) :
    LinearMap.compLeft (gY j2) (Finset (Fin (d + 1))) ∘ₗ wZ K (d := d) z t =
      wY (d := d) j2 z t ∘ₗ LinearMap.compLeft (gY j2) (Finset (Fin (d + 1))) := by sorry
