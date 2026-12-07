-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_logPeriod_idealInv_mul_063ba12ca1ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:54.064094+00:00
-- url     : https://prove2.me/submissions/87fa82a3-0c41-4f18-afcc-821479826de3

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_da.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsMean
import Definitions.hex_9b.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPeriodLatticeCM
import Definitions.hex_51.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PMeanOverEmbeddings
import Theorems.hex_50.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeDiscr_lattice_cf9e27fa7b82


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField NumberField.InfinitePlace GroundTheory.Global GroundTheory.Global.Elliptic Module
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution {S : PrimeDiscriminant K} (hArea : IdealInvArea.Statement S)
    (σ : K →+* ℂ) (L : PeriodPair) (hL : latticeEnd L = cmRing σ) (𝔞 : (Ideal (𝓞 K))⁰)
    (hw : discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔞) ≠ 0) :
    logPeriod (idealLattice σ ↑(FractionalIdeal.mk0 K 𝔞)⁻¹ * L.lattice) =
      logPeriod L.lattice - Real.log (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) +
        (1 / 6) * Real.log ‖discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔞)‖ := by
  have hΔ : latticeDiscr L.lattice ≠ 0 := by
    rw [latticeDiscr_lattice]
    exact discr_ne_zero L
  have hA : 0 < latticeArea L.lattice := ZLattice.covolume_pos L.lattice MeasureTheory.volume
  have hN : (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors 𝔞)
  have hD : latticeDiscr (idealLattice σ ↑(FractionalIdeal.mk0 K 𝔞)⁻¹ * L.lattice) =
      discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔞) * latticeDiscr L.lattice := by
    rw [discrRatio, div_mul_cancel₀ _ hΔ]
  unfold logPeriod
  rw [hArea σ L hL 𝔞, hD, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hw) (norm_ne_zero_iff.2 hΔ),
    div_right_comm, Real.log_div (div_pos hA Real.pi_pos).ne' hN]
  ring
end GroundTheory.Heights₂.Heights.ChowlaSelberg
