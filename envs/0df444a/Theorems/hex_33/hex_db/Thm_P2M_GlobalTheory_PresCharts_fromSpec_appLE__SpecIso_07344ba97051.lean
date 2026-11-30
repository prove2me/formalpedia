-- Prove2me | Theorems.hex_33.hex_db.Thm_P2M_GlobalTheory_PresCharts_fromSpec_appLE__SpecIso_07344ba97051
-- name    : P2M_GlobalTheory_PresCharts_fromSpec_appLE__SpecIso_07344ba97051
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:31:19.285232+00:00
-- url     : https://prove2.me/theorems/33db1404-2cb3-5fca-8a2e-6cb43d802ce8
-- title:
--   P2 M Global Theory Pres Charts from Spec app LE  Spec Iso 07344ba97051: P2 M Global Theory Pres Charts from Spec app LE  Spec Iso 07344ba97051
-- statement:
--   The P2 M Global Theory Pres Charts from Spec app LE  Spec Iso 07344ba97051 construction uses the P2 M Global Theory Pres Charts from Spec app LE  Spec Iso 07344ba97051 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartsSquareZeroPresentedScheme.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartsSquareZeroPresentedScheme.lean#L76-L82

import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsSquareZeroPresentedScheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PresCharts
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {X₀ : Scheme.{0}}
  {s₀ : X₀ ⟶ Sp R₀} {S : Sys I π s₀} {X : Scheme.{0}} {s : X ⟶ Sp R} {i : X₀ ⟶ X}

theorem P2M_GlobalTheory_PresCharts_fromSpec_appLE__SpecIso_07344ba97051 {Y : Scheme.{0}} {U : Y.Opens} (hU : IsAffineOpen U) (e : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ e ≫ (Scheme.ΓSpecIso Γ(Y, U)).hom = 𝟙 _ := by sorry

alias «GlobalTheory».«PresCharts».«fromSpec_appLE_ΓSpecIso» := P2M_GlobalTheory_PresCharts_fromSpec_appLE__SpecIso_07344ba97051
