-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.PGap.ae_eq_cosetAvg_of_mem_invariantSubspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:42:55.385588+00:00
-- url     : https://prove2.me/submissions/1e54dea3-1c4b-43e2-b63b-4b1e43c64e0b

import Definitions.hex_24.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGapAvg
import Definitions.hex_1f.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_MeasurableLift
import Definitions.hex_d7.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AeEqCosetAvgOfMemInvariantSubspace
import Theorems.hex_c3.hex_51.Thm_PositivityTheory_KB_SpectralGap_PGap_u_inv
import Theorems.hex_f8.hex_69.Thm_PositivityTheory_KB_SpectralGap_PGap_good_avg
import Theorems.hex_8a.hex_fa.Thm_PositivityTheory_KB_SpectralGap_PGap_ip_zero
import Theorems.hex_37.hex_d1.Thm_PositivityTheory_KB_SpectralGap_PGap_cls_eq_iff
import Theorems.hex_fa.hex_ec.Thm_PositivityTheory_KB_SpectralGap_PGap_cls_inner
import Theorems.hex_42.hex_27.Thm_PositivityTheory_KB_SpectralGap_PGap_cls_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.PGap
variable {Λ S : Type} [Group Λ] [Countable Λ] [Group S] [MeasurableSpace S] [MeasurableMul S]
  {μ : Measure S} [μ.IsMulLeftInvariant] {j : Λ →* S}
  (hU : Unfold) (hj : Function.Injective j) {B : Subgroup Λ} {DB : Set S}
  (hDB : IsFundamentalDomain (B.map j) DB μ)
include hU hj hDB
namespace PositivityTheory.KB.SpectralGap.PGap
theorem _root_.solution {E : Subgroup Λ} (hBE : B ≤ E) (hi : (B.subgroupOf E).index ≠ 0) {DE : Set S}
    (hDE : IsFundamentalDomain (E.map j) DE μ) {u : S → ℝ} (hu : Good j B μ DB u)
    (hW : cls j B μ DB u ∈ W j B μ DB E) : u =ᵐ[μ.restrict DB] avg j B E u := by
  have hA : Good j B μ DB (avg j B E u) := good_avg hU hj hDB hBE hi hDE hu
  have hAE : LInv j E (avg j B E u) := u_inv μ hU hj hBE hi hu.2.1
  have hd : Good j B μ DB (fun x => u x - avg j B E u x) :=
    ⟨hu.1.sub hA.1, fun γ hγ x => by simp only [hu.2.1 γ hγ x, hA.2.1 γ hγ x], hu.2.2.sub hA.2.2⟩
  have hR : cls j B μ DB (fun x => u x - avg j B E u x) ∈ R j B μ DB E := ⟨u, hu, hA, rfl⟩
  have h1 : ⟪cls j B μ DB (fun x => u x - avg j B E u x), cls j B μ DB u⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).1 hW _ (Submodule.subset_span hR)
  have h2 : ⟪cls j B μ DB (fun x => u x - avg j B E u x), cls j B μ DB (avg j B E u)⟫_ℝ = 0 := by
    rw [cls_inner hd hA]
    calc ∫ x in DB, (u x - avg j B E u x) * avg j B E u x ∂μ =
          ∫ x in DB, avg j B E u x * (u x - avg j B E u x) ∂μ := by
          congr 1
          funext x
          ring
      _ = 0 := ip_zero hU hj hDB hBE hi hDE hA hAE hu hA
  have hdd : cls j B μ DB (fun x => u x - avg j B E u x) =
      cls j B μ DB u - cls j B μ DB (avg j B E u) := cls_sub hu hA
  have h3 : ⟪cls j B μ DB (fun x => u x - avg j B E u x),
      cls j B μ DB (fun x => u x - avg j B E u x)⟫_ℝ = 0 := by
    nth_rewrite 2 [hdd]
    rw [inner_sub_right, h1, h2, sub_self]
  rw [inner_self_eq_zero, hdd, sub_eq_zero] at h3
  exact (cls_eq_iff hu hA).1 h3
end PositivityTheory.KB.SpectralGap.PGap
