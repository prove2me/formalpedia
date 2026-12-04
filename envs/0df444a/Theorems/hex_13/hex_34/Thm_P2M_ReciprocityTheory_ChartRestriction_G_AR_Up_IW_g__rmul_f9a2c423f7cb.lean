-- Prove2me | Theorems.hex_13.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_g__rmul_f9a2c423f7cb
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_g__rmul_f9a2c423f7cb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:07:26.068951+00:00
-- url     : https://prove2.me/theorems/133485ae-32ee-5837-b434-3033532b0b3a
-- title:
--   P2 M Reciprocity Theory Chart Restriction G AR Up IW g  rmul f9a2c423f7cb: P2 M Reciprocity Theory Chart Restriction G AR Up IW g  rmul f9a2c423f7cb
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G AR Up IW g  rmul f9a2c423f7cb construction uses the P2 M Reciprocity Theory Chart Restriction G AR Up IW g  rmul f9a2c423f7cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfP.lean#L297-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfP.lean#L297-L313

import Definitions.hex_11.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfO
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_50.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_g__rmul_f9a2c423f7cb (hR : NfacRmulStatement (E := E)) {P : Frame X.Ψ r → ℂ} {Fp L : Wt X.Ψ r}
    (hP : IsBEq X Fp P) {s : Fin (nd X) → Frame X.Ψ r → ℂ} (hs : ∀ k, X.IsSec L (s k))
    {x : Frame X.Ψ r} (hx : x ∈ X.dom) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) :
    gφ X P Fp L s (rmul x b) = gφ X P Fp L s x := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«AR».«Up».«IW».«gφ_rmul» := P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_g__rmul_f9a2c423f7cb
