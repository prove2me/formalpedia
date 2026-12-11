-- Prove2me | solution 2 for WindTurbineReversalV2.sam_continuum_variance_falsifies_plugin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:25:49.068423+00:00
-- url     : https://prove2.me/submissions/3490d2a1-9fe6-4a32-ab11-6181cb327c57

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution :
    qLt qNdDualLb qNdPrimLb ∧ qLt qNdPrimLb ⟨0, 1, by decide⟩ ∧
    qLt ⟨0, 1, by decide⟩ qNdPrimUb ∧ qLt qNdPrimUb qNdDualUb ∧
    qLt ⟨392, 100, by decide⟩ (qSub qNdPlug qNdDualUb) ∧
    qLt (qSub qNdPrimLb qNdDualLb) ⟨1, 1000, by decide⟩ ∧
    qLt (qSub qNdDualUb qNdPrimUb) ⟨1, 100, by decide⟩ ∧
    qLt qMnDualLb qMnPrimLb ∧ qLt qMnPrimLb ⟨0, 1, by decide⟩ ∧
    qLt ⟨0, 1, by decide⟩ qMnPrimUb ∧ qLt qMnPrimUb qMnDualUb ∧
    qLt ⟨481, 100, by decide⟩ (qSub qMnPlug qMnDualUb) ∧
    qLt (qSub qMnPrimLb qMnDualLb) ⟨1, 10000, by decide⟩ ∧
    qLt (qSub qMnDualUb qMnPrimUb) ⟨1, 100, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
