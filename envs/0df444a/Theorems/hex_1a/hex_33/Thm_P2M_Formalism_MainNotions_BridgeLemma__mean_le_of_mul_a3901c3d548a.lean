-- Prove2me | Theorems.hex_1a.hex_33.Thm_P2M_Formalism_MainNotions_BridgeLemma__mean_le_of_mul_a3901c3d548a
-- name    : P2M_Formalism_MainNotions_BridgeLemma__mean_le_of_mul_a3901c3d548a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:00:04.037566+00:00
-- url     : https://prove2.me/theorems/1a335afb-966c-5a07-ba53-e3ca9047bf95
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  mean le of mul a3901c3d548a: P2 M Formalism Main Notions Bridge Lemma  mean le of mul a3901c3d548a
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  mean le of mul a3901c3d548a construction uses the P2 M Formalism Main Notions Bridge Lemma  mean le of mul a3901c3d548a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L224-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L224-L241

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_BridgeLemma__mean_le_of_mul_a3901c3d548a {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (what₂ : Finset (LatV D)) (N N' : LatV D → ℕ∞)
    {B K B2 : ℝ} (hB : 0 ≤ B) (h : MeanLe D F0 what₂ N' B)
    (hN : ∀ Λ ∈ what₂, (N Λ : ℝ≥0∞) ≤ (N' Λ : ℝ≥0∞) * ENNReal.ofReal K) (hle : B * K ≤ B2) :
    MeanLe D F0 what₂ N B2 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«mean_le_of_mul» := P2M_Formalism_MainNotions_BridgeLemma__mean_le_of_mul_a3901c3d548a
