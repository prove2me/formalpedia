-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.Jmu.degree_bound_of_holomorphic_continuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:30:06.357804+00:00
-- url     : https://prove2.me/submissions/94c4d53f-09ab-4a03-9852-bc10b329c846

import Definitions.hex_d5.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDeg
import Definitions.hex_1c.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuHC
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_3c.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegreeBoundOfHolomorphicContinuation
import Theorems.hex_e3.hex_22.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_degRatio_of
import Theorems.hex_1c.hex_60.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_degPos_of
import Theorems.hex_04.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_pieri_degree_of_family
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu
theorem _root_.solution [CompleteSpace Wp] [CompleteSpace Wq] (p : KB.Pl P Wp Wq) (F : JFam P.k P.r Wp Wq)
    (lam0 : Fin (2 * P.r + P.k + 1) → ℤ)
    (tau : (Fin (2 * P.r + P.k + 1) → ℤ) → Finset (Fin (2 * P.r + P.k + 1)) → ℂ) (c0 q0 : ℕ) (H : ℝ)
    (hc0 : P.r + 1 ≤ c0) (hN : NormDeg p F lam0 q0) (hSch : SchurH) (hHC : DegHC p F lam0 q0)
    (hF : F.Good p.T.base lam0 q0) (hP0 : Present F lam0) : PieriDegreeConditions p (pieriDataOfFamily p F lam0 tau c0 q0 H) :=
  pieri_degree_of_family p F lam0 tau c0 q0 H hc0 hN (degPos_of hSch p F lam0 q0 hF) (degRatio_of p F lam0 q0 hHC) hP0
end Formalism.FourierDecayAlt.P.CutBP.Jmu
