-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmallSec.ball_char_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:38.613322+00:00
-- url     : https://prove2.me/submissions/9f9ec4b4-6f5f-48f2-9f6f-2ebd1df92063

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_f6.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PFTSecFunOfNotMem
import Theorems.hex_28.hex_88.Thm_GroundTheory_LocalField_localFourier_indicator_valBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.SmallSec
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallSec
namespace GlobalTheory.CompanionTheory.SmallSec
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle)
    (hψ : IsStd ψ) (m : ℕ) (a : F) :
    ∫ t, (valBall F (-(m : ℤ)) : Set F).indicator (fun _ => (1 : ℂ)) t * (ψ (t * a) : ℂ)
        ∂selfDualMeasure ψ =
      (((selfDualMeasure ψ).real (valBall F (-(m : ℤ)) : Set F) : ℝ) : ℂ) *
        (valBall F (m : ℤ) : Set F).indicator (fun _ => (1 : ℂ)) a := by
  obtain ⟨hc, h1, h0⟩ := hψ
  have h := localFourier_indicator_valBall (selfDualMeasure ψ) hc h1 (-(m : ℤ)) a
  rw [h0, zero_sub, neg_neg] at h
  exact h
end GlobalTheory.CompanionTheory.SmallSec
