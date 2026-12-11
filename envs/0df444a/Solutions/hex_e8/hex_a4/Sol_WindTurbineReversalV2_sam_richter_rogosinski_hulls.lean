-- Prove2me | solution 1 for WindTurbineReversalV2.sam_richter_rogosinski_hulls
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:26:17.134232+00:00
-- url     : https://prove2.me/submissions/a403998c-aa75-47b9-bf77-b40dd94ceaaa

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution :
    qLt ⟨-4899, 100, by decide⟩ qNdHullLo ∧ qLt qNdHullLo ⟨-4898, 100, by decide⟩ ∧
    qLt ⟨1962, 100, by decide⟩ qNdHullHi ∧ qLt qNdHullHi ⟨1963, 100, by decide⟩ ∧
    qLt qNdHullLo qNdExact ∧ qLt qNdExact ⟨0, 1, by decide⟩ ∧ qLt ⟨0, 1, by decide⟩ qNdPlug ∧ qLt qNdPlug qNdHullHi ∧
    qLt ⟨-4730, 100, by decide⟩ qMnHullLo ∧ qLt qMnHullLo ⟨-4729, 100, by decide⟩ ∧
    qLt ⟨1829, 100, by decide⟩ qMnHullHi ∧ qLt qMnHullHi ⟨1830, 100, by decide⟩ ∧
    qLt qMnHullLo qMnExact ∧ qLt qMnExact ⟨0, 1, by decide⟩ ∧ qLt ⟨0, 1, by decide⟩ qMnPlug ∧ qLt qMnPlug qMnHullHi := by
  decide
