-- Prove2me | solution 1 for GlobalTheory.BSP.DiscZero.toDisc_injective
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:29:46.501564+00:00
-- url     : https://prove2.me/submissions/61084c1f-2701-4710-8f64-6c165c99be00

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicPropertiesStatement
import Definitions.hex_6c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOneProperties
import Definitions.hex_30.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemBallOfGaugeLt
import Theorems.hex_33.hex_be.Thm_GlobalTheory_BSP_DiscZero_l_pos
import Theorems.hex_25.hex_97.Thm_GlobalTheory_BSP_DiscZero_norm_alg_pow_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscZero
variable {l : ℕ} [hl : Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l]
local notation "𝕎k" => WittVector l k
local notation "Pk" => PreDisc l (0 : WittVector l k) 1
local notation "Dk" => Disc l (0 : WittVector l k) 1
local notation "sI" => IsLocalization.Away.invSelf (S := PreDisc l (0 : WittVector l k) 1) (l : WittVector l k)
theorem solution : Function.Injective (toDisc l (0 : 𝕎k) 1) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => by_contra fun hw0 => ?_
  obtain ⟨m, v, rfl⟩ := WittVector.exists_eq_pow_p_mul' w hw0
  have h := (norm_ofPre l (0 : 𝕎k) 1 _).symm.trans (congrArg norm hw)
  rw [norm_zero] at h
  have h2 := norm_alg_pow_mul v m
  rw [norm_preDisc, h] at h2
  exact (one_div_pos.2 (pow_pos l_pos m)).ne h2
