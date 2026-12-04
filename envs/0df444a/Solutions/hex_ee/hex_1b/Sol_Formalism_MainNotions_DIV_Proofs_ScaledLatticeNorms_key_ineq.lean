-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.key_ineq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:52.00979+00:00
-- url     : https://prove2.me/submissions/f0133e77-ebdf-4fdc-8742-c3609656c4d3

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
namespace Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
theorem _root_.solution {S : Type} [Fintype S] (N r d : S → ℝ) (nb δ H : ℝ) (hnb : 0 < nb) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 3) (hN : ∀ s, |N s - nb| ≤ δ * nb) (hr : ∀ s, 0 ≤ r s) (hd : ∀ s, d s ≤ r s * H)
    (hR : 0 < ∑ s, r s) :
    -(∑ s, N s * d s) / (∑ s, N s * r s) ≤
      -(∑ s, d s) / (∑ s, r s) + 3 * δ * (-(∑ s, d s) / (∑ s, r s) + H) := by
  set R := ∑ s, r s with hRdef
  set U := ∑ s, (r s * H - d s) with hUdef
  have hU : 0 ≤ U := Finset.sum_nonneg (fun s _ => by linarith [hd s])
  have hNlo : ∀ s, nb * (1 - δ) ≤ N s := fun s => by
    have := (abs_le.1 (hN s)).1; nlinarith
  have hNhi : ∀ s, N s ≤ nb * (1 + δ) := fun s => by
    have := (abs_le.1 (hN s)).2; nlinarith
  have h1δ : 0 < 1 - δ := by linarith
  have hN0 : ∀ s, 0 ≤ N s := fun s => le_trans (by positivity) (hNlo s)
  have hNr : nb * (1 - δ) * R ≤ ∑ s, N s * r s := by
    rw [hRdef, Finset.mul_sum]
    exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_right (hNlo s) (hr s))
  have hNu : ∑ s, N s * (r s * H - d s) ≤ nb * (1 + δ) * U := by
    rw [hUdef, Finset.mul_sum]
    exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_right (hNhi s) (by linarith [hd s]))
  have hNu0 : 0 ≤ ∑ s, N s * (r s * H - d s) :=
    Finset.sum_nonneg (fun s _ => mul_nonneg (hN0 s) (by linarith [hd s]))
  have hpos : 0 < nb * (1 - δ) * R := by positivity
  have hD : 0 < ∑ s, N s * r s := lt_of_lt_of_le hpos hNr
  have hs1 : ∑ s, N s * (r s * H - d s) = H * ∑ s, N s * r s - ∑ s, N s * d s := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  have hs2 : U = H * R - ∑ s, d s := by
    rw [hUdef, hRdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  have hq : (∑ s, N s * (r s * H - d s)) / (∑ s, N s * r s) ≤ (1 + 3 * δ) * (U / R) := by
    calc (∑ s, N s * (r s * H - d s)) / (∑ s, N s * r s) ≤ nb * (1 + δ) * U / (nb * (1 - δ) * R) :=
          div_le_div₀ (by positivity) hNu hpos hNr
      _ = (1 + δ) / (1 - δ) * (U / R) := by field_simp
      _ ≤ (1 + 3 * δ) * (U / R) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg hU hR.le)
          rw [div_le_iff₀ h1δ]; nlinarith
  have hl : -(∑ s, N s * d s) / (∑ s, N s * r s) = (∑ s, N s * (r s * H - d s)) / (∑ s, N s * r s) - H := by
    rw [hs1]; field_simp; ring
  have hr' : U / R = H + -(∑ s, d s) / R := by rw [hs2]; field_simp; ring
  rw [hl]
  rw [hr'] at hq
  nlinarith
end Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
