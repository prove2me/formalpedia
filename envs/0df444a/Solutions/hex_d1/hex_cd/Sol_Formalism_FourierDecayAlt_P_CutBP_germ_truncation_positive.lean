-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.germ_truncation_positive
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:26:47.719098+00:00
-- url     : https://prove2.me/submissions/07c9090f-5bb5-4c3e-b814-43f0cab4a475

import Definitions.hex_41.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermFin
import Definitions.hex_9a.hex_58.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowAll
import Definitions.hex_1f.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopAll
import Definitions.hex_6f.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermDone
import Theorems.hex_8e.hex_2a.Thm_Formalism_FourierDecayAlt_P_CutBP_germCutPD_of_data
import Theorems.hex_22.hex_15.Thm_Formalism_FourierDecayAlt_P_CutBP_germ_data_low_levels
import Theorems.hex_ce.hex_72.Thm_Formalism_FourierDecayAlt_P_CutBP_germ_data_top_level
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt
theorem solution (hA : P5.ThmPActual) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
    (p : KB.Pl P Wp Wq) (nn χ : ℝ → ℝ) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (K N : ℕ) (Cb : ℝ)
    (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (hF : KB.CptCoef p.T.base F) (hχ : C6.IsCut0 χ)
    (hnn : ∀ y, 0 < nn y) : GermCutPD p nn χ F Y K N := by
  exact germCutPD_of_data hA p nn χ F Y K N Cb hCb hF hχ hnn germ_data_low_levels germ_data_top_level
