-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutBP.block_growth_bound_of_compact_coef_of_germ_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:46:58.609605+00:00
-- url     : https://prove2.me/submissions/b68a79b6-1712-4663-885d-6901428ec0ec

import Definitions.hex_7f.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermMean
import Definitions.hex_f1.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermContinuityAllLevels
import Definitions.hex_41.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermFin
import Theorems.hex_ac.hex_7e.Thm_Formalism_FourierDecayAlt_P_CutBP_block_growth_bound_of_germ_data
import Theorems.hex_ca.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutBP_germ_continuity_all_levels
import Theorems.hex_36.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutBP_germ_mean_property
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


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
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (hA : P5.ThmPActual) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
    (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (G : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (K N : ℕ) (Cb : ℝ)
    (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (hG : KB.CptCoef p.T.base G) (hnn : ∀ y, 0 < nn y)
    (hL : GermDataLowAll) (hT : GermDataTopAll) : TBB.BlockGrowthBound p nn G Y K N :=
  block_growth_bound_of_germ_data hA p nn G Y K N Cb hCb hG hnn germ_continuity_all_levels hL hT germ_mean_property
end Formalism.FourierDecayAlt.P.CutBP
