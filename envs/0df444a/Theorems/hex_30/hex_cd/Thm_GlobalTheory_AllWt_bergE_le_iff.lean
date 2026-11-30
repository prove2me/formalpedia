-- Prove2me | Theorems.hex_30.hex_cd.Thm_GlobalTheory_AllWt_bergE_le_iff
-- name    : GlobalTheory.AllWt.bergE_le_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:13:29.307198+00:00
-- url     : https://prove2.me/theorems/30cd19a2-a62c-509a-bebc-5b3fbfd649c2
-- title:
--   All Wt: berg E le iff
-- statement:
--   The All Wt construction uses the berg E le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsProbabilityMeasureMuPart.lean#L651-L656
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsProbabilityMeasureMuPart.lean#L651-L656

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1a.hex_c5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_QuotRealize
import Definitions.hex_7f.hex_07.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GlobalBoundRefinements
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SectionInputData
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AllWt
open NumberField IsDedekindDomain MeasureTheory Module
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH
  Formalism.L2.Theta
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c}
variable {r : ℕ} {Cp : Type} {X : Cp → Data E r} {D : D7} (V : HSp D) (dict : GA D V → Σ k, Frame (X k).Ψ r)
variable (μ : Measure (AutQ V))

theorem GlobalTheory.AllWt.bergE_le_iff {la : ∀ k, Wt (X k).Ψ r} (hfin : ∀ P ∈ holSub X la, petE V dict μ la P ≠ ⊤) (y : FPt X) {B : ENNReal} (hB : B ≠ ⊤) :
    bergE V dict μ la y ≤ B ↔
      ∀ P ∈ holSub X la, ENNReal.ofReal (ptN la P ⟨y.1, y.2.1⟩) ^ 2 ≤ B * petE V dict μ la P ^ 2 := by sorry
