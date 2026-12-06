-- Prove2me | Theorems.hex_2e.hex_40.Thm_GlobalTheory_TraceOrth_exists_not_weilIs
-- name    : GlobalTheory.TraceOrth.exists_not_weilIs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:46:23.697391+00:00
-- url     : https://prove2.me/theorems/2e40ee9a-9aa4-5a51-bff6-98875e099f40
-- title:
--   Trace Orth: exists not weil Is
-- statement:
--   The Trace Orth construction uses the exists not weil Is property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaTraceOrthogonality.lean#L476-L534
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaTraceOrthogonality.lean#L476-L534

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.TraceOrth
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {K : Type} [Field K] {x x' : Sp K ⟶ Xo.X}

theorem GlobalTheory.TraceOrth.exists_not_weilIs {Ψ : Gx x ⟶ Gx x'} {Ψ' : Gx x' ⟶ Gx x} (h : IsHomT Ψ) (h' : IsHomT Ψ') {p : ℕ}
    (hp : p.Prime) (hc : Ψ ≫ Ψ' = (mulT Xo.univ.t.G (Over.mk x) (p ^ 2)).left) (hR : AllRat Xo x' (p ^ 3))
    {c : Over.mk x ⟶ Xo.univ.t.G} (h₂ : c ^ p ^ 2 = 1) (h₁ : c ^ p ≠ 1) :
    ∃ (d : Over.mk x' ⟶ Xo.univ.t.G) (e : Over.mk x ⟶ Xo.univ.t.G),
      pt (𝟙 _) (Category.id_comp x') d ≫ Ψ' = pt (𝟙 _) (Category.id_comp x) e ∧ e ^ p = 1 ∧
        ¬ WeilIs Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) e c 1 := by sorry
