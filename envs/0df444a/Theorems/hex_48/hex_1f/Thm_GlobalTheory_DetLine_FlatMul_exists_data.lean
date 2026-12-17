-- Prove2me | Theorems.hex_48.hex_1f.Thm_GlobalTheory_DetLine_FlatMul_exists_data
-- name    : GlobalTheory.DetLine.FlatMul.exists_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:26:51.056914+00:00
-- url     : https://prove2.me/theorems/481f9b13-8608-55d4-b5c0-72d87dff905b
-- title:
--   Flat Mul: exists data
-- statement:
--   The Flat Mul construction uses the exists data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFlatOfConstMulPeriodDeterminant.lean#L147-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFlatOfConstMulPeriodDeterminant.lean#L147-L192

import Mathlib
import Definitions.hex_6c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFramedChartSnc
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_1d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDerivAt0CompLinear
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigFrameMatch
import Definitions.hex_e6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerValMulWedgeCoord
import Definitions.hex_e7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVecEquiv
import Definitions.hex_30.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsComponentSamePeriodSpaceStatement
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_03.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodsInFrameOffBoundary
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExact
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
import Definitions.hex_7f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlatOfConstMulPeriodDeterminant
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5c.hex_80.Thm_GlobalTheory_ArcPointDescent_exists_data
import Theorems.hex_8b.hex_e2.Thm_GlobalTheory_FieldPull_exists_data
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_FlagData_exists_data
import Theorems.hex_38.hex_d5.Thm_GlobalTheory_ZH_PowSec_exists_data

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.FlatMul
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {D : Datum H} {l : Level H}
variable {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}

theorem GlobalTheory.DetLine.FlatMul.exists_data {U : Set (Xo.XF c)} {τ : E →+* ℂ} {e : c.F →+* ℂ} {g₀ : ℕ} {en : Fin g₀ ≃ Pad.Letter D}
    (Fu : Fam Xo c e en) {x : ∀ i, Hor.Idx D τ → (Fu.Di i).La}
    {hm : Fin Fu.n → Matrix (Hor.Idx D τ) (Hor.Idx D τ) E} {σb : RuleY Y} {σ : RuleU Xo c} {κ : ℂ}
    (hτ : τ (H.rt : E) = H.rt0) (hx : ∀ i, IsPerBasis (Fu.Di i) (x i) (hm i)) (hres : Restricts Y U τ σb σ)
    (hval : ∀ (a : CxFr Y e) v w i Q, Per Fu a i Q → FrY Y (compactOf Y U) τ e a.1.1 v w → Match τ a.2 v w →
      σb ℂ a.1.1 v w = κ * perVal c e τ (x i) (hm i) Q)
    {y : Sp ℂ ⟶ Xo.XF c} {v w} (hf : FrU Xo c U τ e y v w)
    {s : Sp ℂ ⟶ Sp (KA l)} {o : Obj D l (baseKA l) s} (m : ObjMap o Xo.univ (y ≫ toX Xo c)) {g : ℕ}
    {u : HolUnif o.t.G o.t.PP.L g} {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ} (hAH : u.IsAH Hm χ)
    {V : Fin D.p → Fin g → ℂ} {W₀ : Fin D.q → Fin g → ℂ} (hV : IsVecs u m.toSABMap.φ v V)
    (hW₀ : IsVecs u m.toSABMap.φ w W₀) :
    ∃ (i : Fin Fu.n) (P₀ : (Fu.Di i).La →+ (Fin g₀ → ℂ)) (P : (Fu.Di i).La →+ (Fin g → ℂ))
      (W : Pad.Letter D → Fin g → ℂ) (Q : (Fu.Di i).La →+ (Pad.Letter D → ℂ)),
      IsPeriod (Fu.Di i) (fun j => Formalism.L2.PjFree.relab c e (en j).1) P₀ ∧ y ≫ toX Xo c = Fu.u i P₀ ∧
      Marked o u (Fu.Di i) (Fu.t i) P ∧ PerData c e (Fu.Di i) Hm P W Q ∧ MatchVec τ W V W₀ ∧
      GoodPer c e τ (x i) (hm i) Q ∧ σ ℂ y v w = κ * perVal c e τ (x i) (hm i) Q := by sorry
