-- Prove2me | Theorems.hex_11.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_zeroModeLift_add_lattice
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.zeroModeLift_add_lattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:05:09.590095+00:00
-- url     : https://prove2.me/theorems/1141775f-89f1-59ba-97c1-a047b7ede958
-- title:
--   Col: zero Mode Lift add lattice
-- statement:
--   The Col construction uses the zero Mode Lift add lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/TranslationZeroModeLift.lean#L88-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/TranslationZeroModeLift.lean#L88-L124

import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound
import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (q : ℕ) {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ}
  (hβ : β ∈ (YB hI hP q).Sec q)
include hI hβ

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.zeroModeLift_add_lattice {x : Vsp X.dim} (hx : x ∈ Ip X I) (v : Vsp X.dim) :
    F0 I q β (v + x) = (X.eps x : ℂ) ^ q * cexp (q * Real.pi * Hf v x + q * Real.pi * Hf x x / 2) * F0 I q β v := by sorry
