-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.pair_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:51:43.871878+00:00
-- url     : https://prove2.me/submissions/aa8ffaf1-049b-42ed-8ca5-205093342f78

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.L2.Th1.G.PairedSquareConstantCoefficients
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
variable {K : Type} [Field K]
namespace Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
theorem _root_.solution {H : Type} [Fintype H] [DecidableEq H] {N0 N1 : ℕ} (u : H → K)
    (x : Fin 4 × ((Bool × H) × Fin N0 × Fin N1)) :
    (∑ y : Fin 4 × ((Bool × H) × Fin N0 × Fin N1), MvPowerSeries.C
        (if x.1 = y.1 ∧ x.2.1.2 = y.2.1.2 ∧ x.2.2 = y.2.2 ∧ x.2.1.1 ≠ y.2.1.1 then u x.2.1.2 else 0) *
        MvPowerSeries.X x * MvPowerSeries.X y :
      MvPowerSeries (Fin 4 × ((Bool × H) × Fin N0 × Fin N1)) K) =
      MvPowerSeries.C (u x.2.1.2) * MvPowerSeries.X x *
        MvPowerSeries.X (x.1, ((!x.2.1.1, x.2.1.2), x.2.2)) := by
  classical
  rw [Finset.sum_eq_single (x.1, ((!x.2.1.1, x.2.1.2), x.2.2))]
  · obtain ⟨a, ⟨⟨b, h⟩, p⟩⟩ := x
    simp
  · rintro ⟨a', ⟨⟨b', h'⟩, p'⟩⟩ _ hne
    obtain ⟨a, ⟨⟨b, h⟩, p⟩⟩ := x
    rw [if_neg]
    · simp
    rintro ⟨rfl, rfl, rfl, hb⟩
    apply hne
    cases b <;> cases b' <;> simp_all
  · simp
end Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
