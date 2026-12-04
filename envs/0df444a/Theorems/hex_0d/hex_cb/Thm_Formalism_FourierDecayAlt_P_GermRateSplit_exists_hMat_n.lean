-- Prove2me | Theorems.hex_0d.hex_cb.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_exists_hMat_n
-- name    : Formalism.FourierDecayAlt.P.GermRateSplit.exists_hMat_n
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:26:49.842111+00:00
-- url     : https://prove2.me/theorems/0dcb92ec-9235-5811-8e3a-1b2f395b0cc1
-- title:
--   Germ Rate Split: exists h Mat n
-- statement:
--   The Germ Rate Split construction uses the exists h Mat n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneSubPowLe.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneSubPowLe.lean#L20-L24

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
import Definitions.hex_5e.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneSubPowLe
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

theorem Formalism.FourierDecayAlt.P.GermRateSplit.exists_hMat_n (a : C.LPt) (ha : ∀ b ∈ a, 1 ≤ b.1 ∧ b.2 ≠ 0) (n : ℕ) (hn : D.ptSize a = n) :
    ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ), U.hMat σ d = D.ptMatN a n := by sorry
