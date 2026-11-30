-- Prove2me | Theorems.hex_34.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_unipotent_mulVec_formula
-- name    : ReciprocityTheory.ChartRestriction.G.FD.Data.unipotent_mulVec_formula
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:43:24.773049+00:00
-- url     : https://prove2.me/theorems/34688e25-78c5-429f-abf1-c2803c4ca38e
-- title:
--   Data: unipotent mul Vec formula
-- statement:
--   The Data construction uses the unipotent mul Vec formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/UnipotentOnHyperbolicComplement.lean#L221-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/UnipotentOnHyperbolicComplement.lean#L221-L225

import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_9b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnipotentOnHyperbolicComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD.Data
variable {r : ℕ} (X : Data E r)
variable (x : Frame X.Ψ r) (τ : X.Ψ) (e : Fin r → ℂ) (δ : (Fin r → ℂ) →ₗ[ℂ] ℂ)

theorem ReciprocityTheory.ChartRestriction.G.FD.Data.unipotent_mulVec_formula (v : Fin r → ℂ) :
    Matrix.mulVec (X.d2n x τ e δ) v = v + (δ (X.d2pi x τ e v) -
      δ (X.d2z x τ e δ) / 2 * X.d2b x τ e v) • e - X.d2b x τ e v • X.d2z x τ e δ := by sorry
