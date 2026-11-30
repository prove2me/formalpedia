-- Prove2me | solution 1 for GlobalTheory.Honda.EvenType.pow_cong_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:57:45.226439+00:00
-- url     : https://prove2.me/submissions/55e4be59-9808-4d6c-9109-bc23648da290

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_56.hex_bc.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_InverseEndoIntegralHolds
import Definitions.hex_ac.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogAdditiveModPrimeStatement
import Definitions.hex_3e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogEigenModPrimeStatement
import Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametricStatement
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHondaTypeEvenFrobeniusPowers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
noncomputable section
open GlobalTheory GlobalTheory.Honda
open GlobalTheory.Honda.EvenType
open Formalism.L2.Th1.C
namespace GlobalTheory.Honda.EvenType
theorem _root_.solution : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (l : ℕ) (σ : K →+* K), Unr K l σ → ∀ w : K, ‖w‖ ≤ 1 → ∀ i : ℕ, ‖w ^ (l ^ i) - (σ ^ i) w‖ < 1 := by
  intro K _ _ l σ hU w hw i
  obtain ⟨-, -, -, -, hiso, hfr⟩ := hU
  have hσ : ∀ i : ℕ, ‖(σ ^ i) w‖ ≤ 1 := by
    intro i
    induction i with
    | zero => simpa using hw
    | succ i ih => rwa [pow_succ', RingHom.mul_def, RingHom.comp_apply, hiso]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' σ, RingHom.mul_def, RingHom.comp_apply, pow_succ, pow_mul,
      show (w ^ l ^ i) ^ l - σ ((σ ^ i) w) =
        ((w ^ l ^ i) ^ l - ((σ ^ i) w) ^ l) + -(σ ((σ ^ i) w) - ((σ ^ i) w) ^ l) by ring]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · have hx : w ^ l ^ i ∈ Formalism.G.unitBall K := pow_mem (show w ∈ Formalism.G.unitBall K from hw) _
      have hy : (σ ^ i) w ∈ Formalism.G.unitBall K := hσ i
      rw [← Commute.geom_sum₂_mul (Commute.all _ _), norm_mul]
      have h1 : ‖∑ j ∈ Finset.range l, (w ^ l ^ i) ^ j * ((σ ^ i) w) ^ (l - 1 - j)‖ ≤ 1 :=
        (sum_mem fun j _ => mul_mem (pow_mem hx _) (pow_mem hy _) : _ ∈ Formalism.G.unitBall K)
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) ih
    · rw [norm_neg]; exact hfr _ (hσ i)
end GlobalTheory.Honda.EvenType
