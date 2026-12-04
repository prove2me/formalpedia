-- Prove2me | Theorems.hex_19.hex_ec.Thm_P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_castM_apply__457cae5f5b54
-- name    : P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_castM_apply__457cae5f5b54
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:51:54.410921+00:00
-- url     : https://prove2.me/theorems/19ec4609-b4d0-5fd9-8894-2543e054a38f
-- title:
--   P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas cast M apply  457cae5f5b54: P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas cast M apply  457cae5f5b54
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas cast M apply  457cae5f5b54 construction uses the P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas cast M apply  457cae5f5b54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbeddingMapApplyFirstBlock.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbeddingMapApplyFirstBlock.lean#L29-L30

import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Definitions.hex_04.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastMCastM
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_dc.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddingMapApplyFirstBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants

theorem P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_castM_apply__457cae5f5b54 {k a b : ℕ} (h : a = b) (g : B.Mat k a) (i j : Fin (2 * b + k + 1)) :
    D.castM h g i j = g (Fin.cast (by rw [h]) i) (Fin.cast (by rw [h]) j) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LeftFubiniLemmas».«castM_apply'» := P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_castM_apply__457cae5f5b54
