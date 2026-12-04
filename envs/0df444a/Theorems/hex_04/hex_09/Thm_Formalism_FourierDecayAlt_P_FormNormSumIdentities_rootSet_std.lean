-- Prove2me | Theorems.hex_04.hex_09.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_rootSet_std
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.rootSet_std
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:10:26.221922+00:00
-- url     : https://prove2.me/theorems/040976b7-e3a0-51eb-80bd-4110be8834dc
-- title:
--   Form Norm Sum Identities: root Set std
-- statement:
--   The Form Norm Sum Identities construction uses the root Set std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L106-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L106-L124

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.rootSet_std (r : ℕ) {g : ℝ} (hg : 0 < g) (b s : ℕ) (hs : 2 ≤ s) (t c : ℂ) :
    G.rootSet s ((-1) ^ (s + 1) * (GermFibreKernels.fs r g (b + (s - 1)) 1 c * GermFibreKernels.fs r g b (s - 1) t ^ (s - 1))) =
      (G.rootSet s (c * t ^ (s - 1))).image (fun z => GermFibreKernels.fs r g b s z) := by sorry
