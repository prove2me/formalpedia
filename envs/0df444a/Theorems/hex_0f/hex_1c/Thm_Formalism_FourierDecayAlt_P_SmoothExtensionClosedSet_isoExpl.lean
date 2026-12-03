-- Prove2me | Theorems.hex_0f.hex_1c.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_isoExpl
-- name    : Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.isoExpl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:11:32.498538+00:00
-- url     : https://prove2.me/theorems/0f1cd761-32c1-587d-b504-ea1a3df25b5e
-- title:
--   Smooth Extension Closed Set: iso Expl
-- statement:
--   The Smooth Extension Closed Set construction uses the iso Expl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FlagStabilizerFixesFrame.lean#L23-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FlagStabilizerFixesFrame.lean#L23-L97

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_4a.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedPointsGramVector
import Definitions.hex_9c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_IsoRightInv
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_ca.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_NsqMulVecLe
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_2c.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PointwiseBoundHolds
import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt PI.PolynomialProperness PI.PolynomialProperness.CoreW
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.isoExpl (H : Matrix (Fin n) (Fin n) ℂ) (m : ι → Fin n → ℂ) (hH : Hᴴ = H) (hHH : H * H = 1)
    (Γi : Matrix ι ι ℂ) (hG : gramOf H m * Γi = 1)
    (hpsd : ∀ x, (∀ i, herm H x (m i) = 0) → 0 ≤ (herm H x x).re)
    (s : Matrix (Fin n) (Fin n) ℂ) (hs : sᴴ * H * s = H) (K : ℝ) (hK : 0 ≤ K)
    (hsm : ∀ i, nsq (s *ᵥ m i) ≤ K) (x : Fin n → ℂ) :
    nsq (s *ᵥ x) ≤ cIso (Fintype.card ι) (∑ j, ∑ k, ‖Γi j k‖) (∑ i, eN (m i)) * (1 + K) ^ 2 * nsq x := by sorry
