-- Prove2me | Theorems.hex_1a.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_intNumMultilinear_apply_ef5521722e0e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_intNumMultilinear_apply_ef5521722e0e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:28:18.744008+00:00
-- url     : https://prove2.me/theorems/1aa4936c-f639-54f5-ba23-332f900e77e6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel int Num Multilinear apply ef5521722e0e: P2 M Ground Theory Heights  Heights Hilbert Samuel int Num Multilinear apply ef5521722e0e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel int Num Multilinear apply ef5521722e0e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel int Num Multilinear apply ef5521722e0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegTwist.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegTwist.lean#L32-L36

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_57.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedOne
import Definitions.hex_68.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedMixedNonneg
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_0f.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDivPrincipalDegree
import Definitions.hex_99.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_intNumMultilinear_apply_ef5521722e0e {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (I : Ideal (MRingOver ℚ ι)) (n : ℕ) (hI : NumbersDVR.IsMultiHomogIdeal I)
    (hr : NumbersDVR.IsRelevant I) (hd : FieldNumbers.relDim I = n) (bs : Fin n → K → ℤ) :
    intNumMultilinear I n hI hr hd bs = NumbersDVR.intNum ℚ I bs := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«intNumMultilinear_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_intNumMultilinear_apply_ef5521722e0e
