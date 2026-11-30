-- Prove2me | Theorems.hex_26.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_etale_transfer
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.IW.etale_transfer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:10:27.916264+00:00
-- url     : https://prove2.me/theorems/2604fe6b-a4c9-5e89-9262-fb63211deea0
-- title:
--   IW: etale transfer
-- statement:
--   The IW construction uses the etale transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfK.lean#L138-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfK.lean#L138-L194

import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_a6.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfK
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
open scoped ContDiff Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.IW.etale_transfer (hLU : LUStatement (E := E)) {L : Wt X.Ψ r} {w0 : Frame X.Ψ r → ℂ}
    {s : Fin (nd X) → Frame X.Ψ r → ℂ} (hw0 : X.IsSec L w0) (hs : ∀ k, X.IsSec L (s k))
    {xa : Frame X.Ψ r} (hxa : xa ∈ X.dom)
    (hdet : (fderiv ℂ (fun z => sig X w0 s (cpt X xa z)) 0).det ≠ 0)
    {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r)
    {x1 : Frame X.Ψ r} (ho1 : IsOrth X x1) {b1 : Frame X.Ψ r} (hb1 : b1 ∈ Bor X.Ψ r)
    (hy : lact γ (rmul xa b) = rmul x1 b1) (hw1 : w0 x1 ≠ 0) :
    (fderiv ℂ (fun z => sig X w0 s (cpt X x1 z)) 0).det ≠ 0 := by sorry
