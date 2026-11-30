-- Prove2me | Theorems.hex_3b.hex_77.Thm_Formalism_L2_Pj_l2Norm_smul_alt
-- name    : Formalism.L2.Pj.l2Norm_smul_alt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:10:56.02208+00:00
-- url     : https://prove2.me/theorems/3b77dfad-c331-4081-bac7-2352bc7c0abc
-- title:
--   Pj: l2 Norm smul alt
-- statement:
--   The Pj construction uses the l2 Norm smul alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/EquivariantFiniteGroup.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/EquivariantFiniteGroup.lean#L116-L119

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

theorem Formalism.L2.Pj.l2Norm_smul_alt {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) (dict : GA D V → Σ c, Frame (X c).Ψ r)
    (mu : GA D V → ℂ) (h : JMemL2 V σ rd dict mu) (a : K) (f : C) :
    l2NormAlt V σ rd dict mu h (a • f) = ‖σ a‖ * l2NormAlt V σ rd dict mu h f := by sorry
