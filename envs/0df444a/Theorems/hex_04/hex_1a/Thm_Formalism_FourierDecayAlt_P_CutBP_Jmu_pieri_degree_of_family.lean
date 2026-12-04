-- Prove2me | Theorems.hex_04.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_pieri_degree_of_family
-- name    : Formalism.FourierDecayAlt.P.CutBP.Jmu.pieri_degree_of_family
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:19:43.921508+00:00
-- url     : https://prove2.me/theorems/041aaec7-5137-545d-bba8-b8db7b36c577
-- title:
--   Jmu: pieri degree of family
-- statement:
--   The Jmu construction uses the pieri degree of family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJmuDeg.lean#L53-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJmuDeg.lean#L53-L106

import Definitions.hex_88.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmu
import Definitions.hex_d5.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.Jmu.pieri_degree_of_family (p : KB.Pl P Wp Wq) (F : JFam P.k P.r Wp Wq) (lam0 : Fin (2 * P.r + P.k + 1) → ℤ)
    (tau : (Fin (2 * P.r + P.k + 1) → ℤ) → Finset (Fin (2 * P.r + P.k + 1)) → ℂ) (c0 q0 : ℕ) (H : ℝ)
    (hc0 : P.r + 1 ≤ c0) (hN : NormDeg p F lam0 q0) (hpos : DegPos p F lam0 q0) (hR : DegRatio p F lam0 q0)
    (hP0 : Present F lam0) : PieriDegreeConditions p (pieriDataOfFamily p F lam0 tau c0 q0 H) := by sorry
