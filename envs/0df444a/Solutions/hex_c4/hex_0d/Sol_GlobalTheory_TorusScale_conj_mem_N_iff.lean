-- Prove2me | solution 1 for GlobalTheory.TorusScale.conj_mem_N_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:48:16.009803+00:00
-- url     : https://prove2.me/submissions/12ddede5-a35d-4941-bb42-6882d92dbb1a

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Definitions.hex_5a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacter
import Theorems.hex_8b.hex_09.Thm_GlobalTheory_TorusScale_conj_diag
import Theorems.hex_a8.hex_45.Thm_GlobalTheory_TorusScale_conj_mem_N

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TorusScale
variable {k r : ℕ}
namespace GlobalTheory.TorusScale
theorem _root_.solution (d : Fin (2 * r + k + 1) → ℂ) (hd : ∀ i, d i ≠ 0)
    (h : ∀ i j, Hpk k r i j ≠ 0 → star (d i) * d j = 1) (n : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    n ∈ Nset k r ↔ diagonal d * n * (diagonal d)⁻¹ ∈ Nset k r := by
  refine ⟨conj_mem_N d hd h, fun hn => ?_⟩
  have hd' : ∀ i, (d i)⁻¹ ≠ 0 := fun i => inv_ne_zero (hd i)
  have := conj_mem_N (fun i => (d i)⁻¹) hd'
    (fun i j hij => by rw [star_inv₀, ← mul_inv, h i j hij, inv_one]) hn
  convert this using 1
  ext i j
  rw [conj_diag _ hd', conj_diag _ hd]
  have := hd i
  have := hd j
  field_simp
end GlobalTheory.TorusScale
