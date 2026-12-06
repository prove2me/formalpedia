-- Prove2me | Theorems.hex_02.hex_11.Thm_Formalism_FourierDecayAlt_P_CutBP_block_growth_bound_of_compact_coef
-- name    : Formalism.FourierDecayAlt.P.CutBP.block_growth_bound_of_compact_coef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:12:23.416729+00:00
-- url     : https://prove2.me/theorems/0211d42d-7e18-5c48-82b5-ccbf6922dc97
-- title:
--   Cut BP: block growth bound of compact coef
-- statement:
--   The Cut BP construction uses the block growth bound of compact coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermDone.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermDone.lean#L16-L21

import Definitions.hex_41.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermFin
import Definitions.hex_9a.hex_58.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowAll
import Definitions.hex_1f.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopAll
import Definitions.hex_6f.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermDone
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

theorem Formalism.FourierDecayAlt.P.CutBP.block_growth_bound_of_compact_coef (hA : P5.ThmPActual) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
    (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (G : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (K N : ℕ) (Cb : ℝ)
    (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (hG : KB.CptCoef p.T.base G) (hnn : ∀ y, 0 < nn y) :
    TBB.BlockGrowthBound p nn G Y K N := by sorry
