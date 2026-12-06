-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.phi_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:57:26.578413+00:00
-- url     : https://prove2.me/submissions/d499b49d-684d-4254-acb2-b8fa3ddd8f60

import Definitions.hex_87.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_VaddInvBotProd
import Definitions.hex_94.hex_54.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_CountableProdSub
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Pointwise
open MeasureTheory
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
variable {U N Z N' : Type} [AddCommGroup U] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup N']
  [MeasurableSpace U] [MeasurableSpace N] [MeasurableSpace Z] [MeasurableSpace N']
  [MeasurableAdd₂ U] [MeasurableAdd₂ N] [MeasurableAdd₂ Z] [MeasurableAdd₂ N'] [MeasurableNeg Z] [MeasurableSub₂ Z]
  {νu : Measure U} [SFinite νu] {lam : Measure N} [SFinite lam] [lam.IsAddLeftInvariant]
  {μZ : Measure Z} [SFinite μZ] [μZ.IsAddLeftInvariant] [μZ.IsAddRightInvariant] {lam' : Measure N'} [SFinite lam']
  {ΓN : AddSubgroup N} {ΓZ : AddSubgroup Z} {ΓN' : AddSubgroup N'} [Countable ΓN] [Countable ΓZ] [Countable ΓN']
  {P : N ≃ᵐ (Z × N')} {c : ℝ≥0∞} {𝓖 : Set N} {𝓩 : Set Z} {𝓖' : Set N'} {τ : U × N' → Z}
namespace PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
theorem _root_.solution (hPadd : ∀ a b, P (a + b) = P a + P b) (p q : U × N) :
    phi (U := U) P (p + q) = phi P p + phi P q := by
  show ((P (p.2 + q.2)).2, (p.1 + q.1, (P (p.2 + q.2)).1)) = _
  rw [hPadd]
  rfl
end PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
