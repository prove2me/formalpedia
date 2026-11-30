-- Prove2me | Theorems.hex_31.hex_73.Thm_GlobalTheory_Ex_IntVal_le_wchart
-- name    : GlobalTheory.Ex.IntVal.le_wchart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:35:41.188933+00:00
-- url     : https://prove2.me/theorems/31738843-32aa-5989-9c5e-666abd7a0e7b
-- title:
--   Int Val: le wchart
-- statement:
--   The Int Val construction uses the le wchart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationValuesIntOfAdmissibleBase.lean#L130-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationValuesIntOfAdmissibleBase.lean#L130-L136

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.IntVal
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} {ν : NumOf D F N} {S : ValuationSubring F}

theorem GlobalTheory.Ex.IntVal.le_wchart (hI : ν.Integral S) {Y : Scheme.{0}} {K : Type} [Fintype K] (φ : K → (Y ⟶ D.P.A.left))
    (r₀ : Sp S ⟶ Y) (h : ∀ k, (spMap S.subtype ≫ r₀) ≫ φ k ≫ D.P.A.hom = (TF (R := R) F).hom) :
    ⊤ ≤ r₀ ⁻¹ᵁ LB.wchart D.P.L φ fun k => ν.J ((spMap S.subtype ≫ r₀) ≫ φ k) := by sorry
