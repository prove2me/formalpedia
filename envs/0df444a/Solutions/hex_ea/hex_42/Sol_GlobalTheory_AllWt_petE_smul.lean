-- Prove2me | solution 1 for GlobalTheory.AllWt.petE_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:32:29.931751+00:00
-- url     : https://prove2.me/submissions/8b3adeb7-ee61-44a7-8249-2fda49e4181b

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1a.hex_c5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_QuotRealize
import Definitions.hex_7f.hex_07.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GlobalBoundRefinements
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SectionInputData
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Theorems.hex_b8.hex_95.Thm_Formalism_L2_Pj_pnorm_smul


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
namespace GlobalTheory.AllWt
theorem _root_.solution (la : ∀ k, Wt (X k).Ψ r) (a : ℂ) (P : FDSec X) :
    petE V dict μ la (a • P) = ENNReal.ofReal ‖a‖ * petE V dict μ la P := by
  have : (fun q : AutQ V => ptN la (a • P) (dict q.out)) = ‖a‖ • fun q : AutQ V => ptN la P (dict q.out) :=
    funext fun q => pnorm_smul _ _ a _ _
  rw [petE, this, eLpNorm_const_smul, petE, Real.enorm_eq_ofReal (norm_nonneg a)]
end GlobalTheory.AllWt
