-- Prove2me | solution 1 for Formalism.L2.Pj.l2Norm_nonneg_bis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:41:28.387704+00:00
-- url     : https://prove2.me/submissions/eceaaed7-2f88-4c16-a786-a726074316c6

import Mathlib
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_81.hex_06.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open MeasureTheory NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.L2 Formalism.L2.Pj
variable {D : D7} {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {Comp : Type}
variable (V : HSp D)
variable {K : Type} [Field K] {C : Type} [AddCommGroup C] [Module K C] (σ : K →+* ℂ)
namespace Formalism.L2.Pj
theorem _root_.solution {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) (dict : GA D V → Σ c, Frame (X c).Ψ r)
    (mu : GA D V → ℂ) (h : JMemL2 V σ rd dict mu) (f : C) : 0 ≤ l2NormAlt V σ rd dict mu h f := norm_nonneg _
end Formalism.L2.Pj
