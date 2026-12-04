-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ER.adj_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:55:23.520007+00:00
-- url     : https://prove2.me/submissions/cf4e55d1-99a0-41e8-b775-3e474caa6bed

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Theorems.hex_67.hex_a0.Thm_Formalism_FourierDecayAlt_P_B4_ckOn_mono
import Theorems.hex_ab.hex_04.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_mono
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_89.hex_1c.Thm_Formalism_FourierDecayAlt_P_b_any_of_xi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.ER
theorem _root_.solution (hA : CapAdj) (hF : CapThFacts) (hB : BetaCongr) (D : B.RealPlaceData k r Wp Wq) {A : ℝ}
    (hAB : B.AB k r ≤ A) {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : conj s = s) (x : Bool × ℝ)
    {H H' : B.Mat k r → (Wq →L[ℂ] Wp)} (hH : Good D A (2 * r + k + 1 + 5) c H)
    (hH' : Good D A (2 * r + k + 1 + 5) c H') :
    B.beta D (opL k r s x H) H' = B.beta D H (opL k r s x H') := by
  set Θ := capTh k r Wp Wq s (x.2 : ℂ) with hΘ
  obtain ⟨hord, hSC, hCo, hPC, hApp⟩ := hF k r Wp Wq D s (x.2 : ℂ) c (B.opOrder Θ + 5)
  obtain ⟨_, _, _, _, _, _, hP⟩ := Formalism.FourierDecayAlt.P.b_any_of_xi k r Wp Wq D A hAB
  have hHc : B.InCC (A + 0) (B.opOrder Θ + 5) H := by rw [add_zero, hord]; exact hH.2.1
  have hH'c : B.InCC (A + 0) (B.opOrder Θ + 5) H' := by rw [add_zero, hord]; exact hH'.2.1
  have h1 := hP Θ c 0 hc le_rfl hSC hCo hPC H H' hHc hH'c hH.2.2 hH'.2.2
  have h0 : B.beta D (opL k r s x H) H' = B.beta D (B.opApply Θ H) H' :=
    hB k r Wp Wq D _ _ _ _ (fun g hg => (hApp H (Formalism.FourierDecayAlt.P.B5.ckOn_mono le_top hH.1) g hg).symm)
      (fun _ _ => rfl)
  have h2 : B.beta D H (B.opAdj Θ H') = B.beta D H (opL k r s x H') :=
    hB k r Wp Wq D _ _ _ _ (fun _ _ => rfl) (fun g hg => by
      rw [hΘ, hA k r Wp Wq s (x.2 : ℂ) H' hH'.1 g hg, hs, Complex.conj_ofReal]; rfl)
  rw [h0, h1, h2]
end Formalism.FourierDecayAlt.P.CutMP.ER
