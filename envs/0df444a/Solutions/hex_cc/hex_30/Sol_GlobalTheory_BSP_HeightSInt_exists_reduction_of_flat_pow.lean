-- Prove2me | solution 1 for GlobalTheory.BSP.HeightSInt.exists_reduction_of_flat_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:42.439088+00:00
-- url     : https://prove2.me/submissions/3c7f7153-8f5c-4a77-84fa-9870d3936d39

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFacts
import Definitions.hex_bb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralWittElementOfEvaluation
import Theorems.hex_b3.hex_8b.Thm_GlobalTheory_BSP_HeightSInt_reduction_X_eq_flat
import Theorems.hex_2b.hex_2b.Thm_GlobalTheory_BSP_HeightSInt_reduction_l_mul_eq_zero
import Theorems.hex_9f.hex_ff.Thm_GlobalTheory_BSP_HeightSInt_reduction_decomposition
import Theorems.hex_4d.hex_2a.Thm_GlobalTheory_BKReal_PiSys_flat_ne_zero
import Theorems.hex_94.hex_b5.Thm_GlobalTheory_BSP_FlatDisc_flat_ne_zero
import Theorems.hex_53.hex_e6.Thm_GlobalTheory_BSP_FlatDisc_not_isUnit_flat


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
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.HeightSInt
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
variable (bk : BK K)
namespace GlobalTheory.BSP.HeightSInt
theorem _root_.solution {m : ℕ} {x : OCb l} {s : bk.S} (h : bk.flat ^ m * x = e0 bk s) : ∃ s₀ : bk.S, x = e0 bk s₀ := by
  have hf := FlatDisc.flat_ne_zero bk
  rcases reduction_decomposition bk s with ⟨s', rfl⟩ | ⟨j, t, ht, s', -, he⟩
  · rw [reduction_l_mul_eq_zero] at h
    exact ⟨0, by rw [map_zero]; exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hf)⟩
  · rw [he] at h
    by_cases hmj : m ≤ j
    · refine ⟨X ^ (j - m) * t, ?_⟩
      rw [map_mul, map_pow, reduction_X_eq_flat]
      refine mul_left_cancel₀ (pow_ne_zero m hf) ?_
      rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmj]
    · exfalso
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 hmj)
      have h2 : bk.flat ^ (k + 1) * x = e0 bk t := by
        refine mul_left_cancel₀ (pow_ne_zero j hf) ?_
        rw [← h, ← mul_assoc, ← pow_add]; ring_nf
      rw [← h2, pow_succ, mul_assoc, mul_comm, mul_assoc] at ht
      exact FlatDisc.not_isUnit_flat bk (isUnit_of_mul_isUnit_left ht)
end GlobalTheory.BSP.HeightSInt
