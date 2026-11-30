-- Prove2me | Theorems.hex_15.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FujitaDevissage_cechHc_point_subsingleton_2112fc364dfd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FujitaDevissage_cechHc_point_subsingleton_2112fc364dfd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:49.829123+00:00
-- url     : https://prove2.me/theorems/15fedbe5-ef52-5553-abf2-4731e780c4ea
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fujita Devissage cech Hc point subsingleton 2112fc364dfd: P2 M Ground Theory Heights  Heights Hilbert Samuel Fujita Devissage cech Hc point subsingle
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fujita Devissage cech Hc point subsingleton 2112fc364dfd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fujita Devissage cech Hc point subsingleton 2112fc364dfd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StFujitaDevissage.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StFujitaDevissage.lean#L26-L39

import Mathlib
import Definitions.hex_ea.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaOne
import Definitions.hex_f1.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StFujitaDevissage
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FujitaDevissage

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FujitaDevissage_cechHc_point_subsingleton_2112fc364dfd {M : Type} [AddCommGroup M] [Module (MRingOver ℚ pointIdx) M] [Module ℚ M]
    [IsScalarTower ℚ (MRingOver ℚ pointIdx) M] (𝓜 : (Unit → ℤ) → Submodule ℚ M) (d : Unit → ℤ) (i : ℕ)
    (hi : 1 ≤ i) : Subsingleton (KH.cechHc pointIdx 𝓜 d i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FujitaDevissage».«cechHc_point_subsingleton» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FujitaDevissage_cechHc_point_subsingleton_2112fc364dfd
