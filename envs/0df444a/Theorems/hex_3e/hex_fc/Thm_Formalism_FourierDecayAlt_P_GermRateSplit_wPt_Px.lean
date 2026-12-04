-- Prove2me | Theorems.hex_3e.hex_fc.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_wPt_Px
-- name    : Formalism.FourierDecayAlt.P.GermRateSplit.wPt_Px
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:14:22.902185+00:00
-- url     : https://prove2.me/theorems/3efcb7a7-9807-5380-b852-7864af0c3dde
-- title:
--   Germ Rate Split: w Pt Px
-- statement:
--   The Germ Rate Split construction uses the w Pt Px property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L356-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L356-L369

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_29.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightProductGermIndep
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section

theorem Formalism.FourierDecayAlt.P.GermRateSplit.wPt_Px (TT : ℝ) (H : C.LPt) (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (hr : D.ptSize H + n + 1 = r + 1) (t c : ℂ)
    (hG : D.ptG TT r (H ++ [(n, t), (1, c)]) ≠ 0) :
    Top.wPt TT r (H ++ [(n, t), (1, c)]) = Complex.normSq c / (Complex.normSq c - TT) := by sorry
