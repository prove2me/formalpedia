-- Prove2me | Theorems.hex_0d.hex_5d.Thm_Formalism_FourierDecayAlt_P_CutBP_cutN_ccle_unif
-- name    : Formalism.FourierDecayAlt.P.CutBP.cutN_ccle_unif
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:31:58.209058+00:00
-- url     : https://prove2.me/theorems/0d5d0e95-5d45-575d-834a-f2e4bf7e8de3
-- title:
--   Cut BP: cut N ccle unif
-- statement:
--   The Cut BP construction uses the cut N ccle unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFApxDom.lean#L52-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFApxDom.lean#L52-L71

import Definitions.hex_87.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopForm
import Definitions.hex_1b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDom
import Definitions.hex_d6.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CccoefMono
import Definitions.hex_3f.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.cutN_ccle_unif {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : B.Mat k r → E) (A : ℝ)
    (m : ℕ) (bf : ℝ) (hbf : B.CCle A m f bf) :
    ∃ b : ℝ, ∀ n : ℕ, B.CCle (A - 1) m (fun g => cutN k r n g • f g) b := by sorry
