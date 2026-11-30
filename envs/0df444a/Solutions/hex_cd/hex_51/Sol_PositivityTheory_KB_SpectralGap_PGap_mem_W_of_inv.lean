-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.PGap.mem_W_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:42:57.521148+00:00
-- url     : https://prove2.me/submissions/9da5d059-2bd5-4541-b7a3-f8f9e47439bd

import Definitions.hex_24.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGapAvg
import Definitions.hex_1f.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_MeasurableLift
import Definitions.hex_d7.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AeEqCosetAvgOfMemInvariantSubspace
import Theorems.hex_8a.hex_fa.Thm_PositivityTheory_KB_SpectralGap_PGap_ip_zero
import Theorems.hex_fa.hex_ec.Thm_PositivityTheory_KB_SpectralGap_PGap_cls_inner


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
    (hDE : IsFundamentalDomain (E.map j) DE μ) {u : S → ℝ} (hu : Good j B μ DB u) (huE : LInv j E u) :
    cls j B μ DB u ∈ W j B μ DB E := by
  unfold W
  rw [Submodule.mem_orthogonal]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, hr', rfl⟩ := hx
    have hd : Good j B μ DB (fun x => r x - avg j B E r x) :=
      ⟨hr.1.sub hr'.1, fun γ hγ x => by simp only [hr.2.1 γ hγ x, hr'.2.1 γ hγ x], hr.2.2.sub hr'.2.2⟩
    rw [cls_inner hd hu]
    calc ∫ x in DB, (r x - avg j B E r x) * u x ∂μ = ∫ x in DB, u x * (r x - avg j B E r x) ∂μ := by
          congr 1
          funext x
          ring
      _ = 0 := ip_zero hU hj hDB hBE hi hDE hu huE hr hr'
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
end PositivityTheory.KB.SpectralGap.PGap
