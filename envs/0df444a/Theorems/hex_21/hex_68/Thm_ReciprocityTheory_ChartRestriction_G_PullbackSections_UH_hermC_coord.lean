-- Prove2me | Theorems.hex_21.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_hermC_coord
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.hermC_coord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:09.623065+00:00
-- url     : https://prove2.me/theorems/21686643-8fdd-534d-b454-695959c6124a
-- title:
--   UH: herm C coord
-- statement:
--   The UH construction uses the herm C coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnitHmB.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnitHmB.lean#L60-L67

import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_61.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (x : Frame X.Ψ r)

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.hermC_coord (hx : X.IsOrtho x) (τ : X.Ψ) (hdet : (mat x τ).det ≠ 0) (v w : Fin r → E) :
    hermC τ.1 X.Gm (Data.emb τ.1 v) (Data.emb τ.1 w) =
      ∑ a : Fin r, ((sgn X.p0 (a : ℕ) : ℝ) : ℂ) * cv X x τ v a * conj (cv X x τ w a) := by sorry
