-- Prove2me | solution 1 for GlobalTheory.SUSplit.inv_smul_mem_SUset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:56:32.941929+00:00
-- url     : https://prove2.me/submissions/a6f6c887-dc06-4c2d-b972-c5f25d10baa6

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocal
import Theorems.hex_2a.hex_2a.Thm_GlobalTheory_SUSplit_smul_mem_UJset_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUSplit
variable {n : ℕ}
namespace GlobalTheory.SUSplit
theorem _root_.solution {ε : Fin n → Bool} {x : Matrix (Fin n) (Fin n) ℂ} {c : ℂ} (hx : x ∈ UJset ε)
    (hc : ‖c‖ = 1) (hpow : c ^ n = x.det) : c⁻¹ • x ∈ SUset ε := by
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  refine ⟨(smul_mem_UJset_iff (by rw [norm_inv, hc, inv_one])).2 hx, ?_⟩
  rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hpow]
  exact inv_mul_cancel₀ (by rw [← hpow]; exact pow_ne_zero _ hc0)
end GlobalTheory.SUSplit
