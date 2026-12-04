-- Prove2me | Theorems.hex_01.hex_b1.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_embedding_map_apply_first_block
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.embedding_map_apply_first_block
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:49:55.343169+00:00
-- url     : https://prove2.me/theorems/01b11756-8409-5363-a502-ac4a1550cff1
-- title:
--   Left Fubini Lemmas: embedding map apply first block
-- statement:
--   The Left Fubini Lemmas construction uses the embedding map apply first block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbeddingMapApplyFirstBlock.lean#L48-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbeddingMapApplyFirstBlock.lean#L48-L64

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

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.embedding_map_apply_first_block {k p ρ : ℕ} (Z : Matrix (Fin p) (Fin p) ℂ) (γ : B.Mat k ρ) (b : Fin p)
    (i : Fin (2 * (p + ρ) + k + 1)) :
    U.mMap k p ρ Z γ i (U.eB k p ρ (Sum.inl (Sum.inl b))) =
      if hi : p + (2 * ρ + k + 1) ≤ i.val then
        (G.wMat p * Z) ⟨i.val - (p + (2 * ρ + k + 1)), by omega⟩ b else 0 := by sorry
