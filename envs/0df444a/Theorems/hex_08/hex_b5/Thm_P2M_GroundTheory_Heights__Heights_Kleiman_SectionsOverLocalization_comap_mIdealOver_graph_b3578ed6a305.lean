-- Prove2me | Theorems.hex_08.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_comap_mIdealOver_graph_b3578ed6a305
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_comap_mIdealOver_graph_b3578ed6a305
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:33:15.026516+00:00
-- url     : https://prove2.me/theorems/08b52ec7-71a9-588d-97c5-23d5e4f54075
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization comap m Ideal Over graph b3578ed6a305: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization comap m Ideal Over
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization comap m Ideal Over graph b3578ed6a305 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization comap m Ideal Over graph b3578ed6a305 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeMIdealOverGraph.lean#L116-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeMIdealOverGraph.lean#L116-L127

import Mathlib
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_comap_mIdealOver_graph_b3578ed6a305 (x : Fin (N + 1) → Ω) (s : Fin m → Ω) :
    (mIdealOver S (graphVec x s)).comap
        (rename fun a : Fin (N + 1) => (⟨baseBlock, a⟩ : Σ b, graphIdx N m b)) =
      Kleiman.primeOf (S := S) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«comap_mIdealOver_graph» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_comap_mIdealOver_graph_b3578ed6a305
