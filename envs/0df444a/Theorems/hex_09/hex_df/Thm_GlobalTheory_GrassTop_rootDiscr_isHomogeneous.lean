-- Prove2me | Theorems.hex_09.hex_df.Thm_GlobalTheory_GrassTop_rootDiscr_isHomogeneous
-- name    : GlobalTheory.GrassTop.rootDiscr_isHomogeneous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:44:11.293312+00:00
-- url     : https://prove2.me/theorems/09df76a8-f39e-5b14-a9ba-27dae4ff2fc6
-- title:
--   Grass Top: root Discr is Homogeneous
-- statement:
--   The Grass Top construction uses the root Discr is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRelativeTangentTopChernIsHomogeneousCmType.lean#L21-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRelativeTangentTopChernIsHomogeneousCmType.lean#L21-L42

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_9c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernIsHomogeneousCmType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
open GlobalTheory GlobalTheory.GrassTop

theorem GlobalTheory.GrassTop.rootDiscr_isHomogeneous {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) :
    (rootDiscr Dw.mult).IsHomogeneous
      (Fintype.card (GlobalTheory.AllWt.Psi H) * (Dw.p * (Dw.p - 1) / 2 + Dw.q * (Dw.q - 1) / 2)) := by sorry
