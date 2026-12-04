-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_AllRowsPCount_mul_coeff_compl__ba738ba9c868
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T19:06:44.814772+00:00
-- url     : https://prove2.me/submissions/6a1069c8-127a-4f2d-955e-454893284ca8

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]
namespace Formalism.L2.SG.Pf.AllRowsPCount
theorem _root_.solution {p q : ι → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ i, q i ↔ ¬ p i)
    (A B : MonoidAlgebra ℂ (∀ i, G i)) (hA : ∀ γ, A.coeff γ ≠ 0 → γ ∈ Sub p)
    (hB : ∀ γ, B.coeff γ ≠ 0 → γ ∈ Sub q) (γ : ∀ i, G i) :
    (A * B).coeff γ = A.coeff (proj p γ) * B.coeff (proj q γ) := by
  have hpq' : proj p γ * proj q γ = γ := by
    funext i
    rw [Pi.mul_apply, proj_apply, proj_apply]
    by_cases h : p i
    · rw [if_pos h, if_neg (fun hq => (hpq i).1 hq h), mul_one]
    · rw [if_neg h, if_pos ((hpq i).2 h), one_mul]
  have e : (proj p γ)⁻¹ * γ = proj q γ := by
    rw [inv_mul_eq_iff_eq_mul, hpq']
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_eq_single (proj p γ), e]
  · intro h hh hne
    have hBz : B.coeff (h⁻¹ * γ) = 0 := by
      by_contra hne'
      apply hne
      calc h = proj p h * proj p (h⁻¹ * γ) := by
            rw [proj_of_mem p (hA h hh), proj_eq_one_of p (hB _ hne') (fun i hi hq => (hpq i).1 hq hi), mul_one]
        _ = proj p γ := by rw [← map_mul, mul_inv_cancel_left]
    show A.coeff h * B.coeff (h⁻¹ * γ) = 0
    rw [hBz, mul_zero]
  · intro _
    exact zero_mul _
end Formalism.L2.SG.Pf.AllRowsPCount
