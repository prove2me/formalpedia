-- Prove2me | solution 1 for PI.BICNZ.coef_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:28:15.48747+00:00
-- url     : https://prove2.me/submissions/1e57bb4a-6f9c-4a3b-98b1-fd1676e14386

import Definitions.hex_97.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Development
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_0c.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Smooth
import Theorems.hex_61.hex_31.Thm_PI_BICNZ_two_le_smooth
import Theorems.hex_71.hex_6d.Thm_PI_BICNZ_curve_contDiffAt
import Theorems.hex_76.hex_a8.Thm_Formalism_FourierDecayAlt_P_dilation_mem_group
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_e4.hex_e0.Thm_Formalism_QuantumDeterminants_WirtingerDerivatives_two_le_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
open PI PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace PI.BICNZ
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Mat k r → (H →L[ℂ] H)) (w : H) (hw : w ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ) (n h : Mt k r)
    (hn : Matrix.of n ∈ UH (Hpk k r)) (hh : Matrix.of h ∈ UH (Hpk k r)) {t₀ : ℝ} (h0 : t₀ ≠ 0) :
    ContDiffAt ℝ 2 (fun t : ℝ => σ (Matrix.of (conjM (aDil k r t) n) * Matrix.of h) w) t₀ := by
  set c : ℝ → Mat k r := fun t => Matrix.of (conjM (aDil k r t) n) * Matrix.of h with hc
  have hmem : ∀ t : ℝ, t ≠ 0 → c t ∈ UH (Hpk k r) := fun t ht =>
    WeylGroupFacts.uh_mul (WeylGroupFacts.uh_mul (WeylGroupFacts.uh_mul (Formalism.FourierDecayAlt.P.dilation_mem_group k r t ht) hn)
      (WeylGroupFacts.uh_inv (Formalism.FourierDecayAlt.P.dilation_mem_group k r t ht))) hh
  have hw' : PI.UpqRep.SmoothOnH (PI.UpqRep.Hpk k r) (fun g => σ g w) := hw
  obtain ⟨U, F, hU, hcU, hF, hFeq⟩ := hw' (c t₀) (hmem t₀ h0)
  have hcd : ContDiffAt ℝ 2 c t₀ := curve_contDiffAt n h h0
  have hFc : ContDiffAt ℝ 2 (F ∘ c) t₀ :=
    ((hF.contDiffAt (hU.mem_nhds hcU)).of_le two_le_smooth).comp t₀ hcd
  refine hFc.congr_of_eventuallyEq ?_
  filter_upwards [hcd.continuousAt.preimage_mem_nhds (hU.mem_nhds hcU), eventually_ne_nhds h0] with t htU ht
  exact hFeq (c t) htU (hmem t ht)
end PI.BICNZ
