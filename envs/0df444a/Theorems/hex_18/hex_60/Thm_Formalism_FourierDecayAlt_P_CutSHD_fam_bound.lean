-- Prove2me | Theorems.hex_18.hex_60.Thm_Formalism_FourierDecayAlt_P_CutSHD_fam_bound
-- name    : Formalism.FourierDecayAlt.P.CutSHD.fam_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:21:13.202267+00:00
-- url     : https://prove2.me/theorems/1860a70b-7643-5d8e-8674-ee058b639811
-- title:
--   Cut SHD: fam bound
-- statement:
--   The Cut SHD construction uses the fam bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHFamJFDeriv.lean#L28-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHFamJFDeriv.lean#L28-L46

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_d2.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamJFOK
import Definitions.hex_2c.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamDeriv
import Definitions.hex_4f.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHCellTie
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_f4.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaConjOfParts
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_98.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GNConjTranspose
import Definitions.hex_ff.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamJFDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSHD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.CutSH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutSHD.fam_bound {E : Type} [NormedAddCommGroup E] (H : ℂ → B.Mat k r → E) {K : Set ℂ} (hK : IsCompact K)
    {C : Set (B.Mat k r)} (hC : IsCompact C)
    (hloc : ∀ t₀ ∈ K, ∀ γ₀ ∈ C ∩ B.GV k r, ∃ (U : Set (ℂ × B.Mat k r)) (f : ℂ × B.Mat k r → E),
      IsOpen U ∧ (t₀, γ₀) ∈ U ∧ ContinuousOn f U ∧ ∀ p ∈ U, p.2 ∈ B.GV k r → H p.1 p.2 = f p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ K, ∀ γ ∈ C ∩ B.GV k r, ‖H t γ‖ ≤ M := by sorry
