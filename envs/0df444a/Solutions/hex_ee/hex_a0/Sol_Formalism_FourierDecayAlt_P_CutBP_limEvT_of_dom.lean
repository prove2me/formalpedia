-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.limEvT_of_dom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:02:10.48339+00:00
-- url     : https://prove2.me/submissions/c17a8ee6-0e7e-4553-be0b-9b93bb498fef

import Definitions.hex_73.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimEvT
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_04.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVLocal
import Definitions.hex_31.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCV
import Definitions.hex_67.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_PtwCut
import Theorems.hex_6c.hex_2e.Thm_Formalism_FourierDecayAlt_P_CutBP_limEvT_of_cut
import Theorems.hex_60.hex_24.Thm_Formalism_FourierDecayAlt_P_CutBP_pointwise_truncation_locality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Matrix MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem solution (p : KB.Pl P Wp Wq) {χ : ℝ → ℝ} (hχ : C6.IsCut0 χ) {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)}
    (hF : B.CkOn ⊤ (B.GV P.k P.r) F) (Y : Finset ℝ) (N : ℕ)
    (hD : ∀ w, TBB.AdmW P p.l0 Y w → w.length ≤ N → DomCut p χ F w) : LimEvT p χ F Y N := by
  exact limEvT_of_cut p hχ hF Y N (fun w _ _ => pointwise_truncation_locality p hχ hF w) hD
