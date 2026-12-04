-- Prove2me | Theorems.hex_15.hex_06.Thm_GlobalTheory_WH_PullCoc_kFam_map
-- name    : GlobalTheory.WH.PullCoc.kFam_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:50:09.266826+00:00
-- url     : https://prove2.me/theorems/150620d5-8189-5b96-853f-e79e9db245ed
-- title:
--   Pull Coc: k Fam map
-- statement:
--   The Pull Coc construction uses the k Fam map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L46-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L46-L59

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
variable {k : Type} [Field k] {ι : Type} [LinearOrder ι] {E E' : Type} [AddCommGroup E] [Module k E]
  [AddCommGroup E'] [Module k E']

theorem GlobalTheory.WH.PullCoc.kFam_map {σ : Type} [LinearOrder σ] (φ : E →ₗ[k] E') (Y : σ → Module.End k E) (Y' : σ → Module.End k E')
    (u v : Module.End k E) (u' v' : Module.End k E') (M : Submodule k E) (M' : Submodule k E') (q : ℤ)
    (hY : ∀ i, φ ∘ₗ Y i = Y' i ∘ₗ φ) (hu : φ ∘ₗ u = u' ∘ₗ φ) (hv : φ ∘ₗ v = v' ∘ₗ φ) (hM : M.map φ ≤ M')
    (f : Finset σ → E) (hf : f ∈ kFam Y u v M q) : (fun T => φ (f T)) ∈ kFam Y' u' v' M' q := by sorry
