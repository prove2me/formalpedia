-- Prove2me | Theorems.hex_3e.hex_e8.Thm_Formalism_FourierDecayAlt_P_JCx4_mc_mollify_gen
-- name    : Formalism.FourierDecayAlt.P.JCx4.mc_mollify_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:46:28.72639+00:00
-- url     : https://prove2.me/theorems/3ee841cd-bc11-5081-b4e0-3a961837d7c5
-- title:
--   JCx4: mc mollify gen
-- statement:
--   The JCx4 construction uses the mc mollify gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L784-L848
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L784-L848

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open MeasureTheory
open scoped Convolution
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

theorem Formalism.FourierDecayAlt.P.JCx4.mc_mollify_gen {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (m : ℕ)
    (h : V → F) (hh : ContDiff ℝ ((m : ℕ∞) : WithTop ℕ∞) h) (hc : HasCompactSupport h) (η δ₀ : ℝ)
    (hη : 0 < η) (hδ : 0 < δ₀) :
    ∃ y : V → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y ∧ HasCompactSupport y ∧
      (∀ g, y g ≠ 0 → ∃ g', dist g g' < δ₀ ∧ h g' ≠ 0) ∧
      ∀ i ≤ m, ∀ g, ‖iteratedFDeriv ℝ i y g - iteratedFDeriv ℝ i h g‖ ≤ η := by sorry
