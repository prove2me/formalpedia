-- Prove2me | Theorems.hex_27.hex_06.Thm_GlobalTheory_LBObs_Model_sig_nat
-- name    : GlobalTheory.LBObs.Model.sig_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:35:22.722117+00:00
-- url     : https://prove2.me/theorems/270607f0-9780-51d3-8d7f-cd67aa5cd784
-- title:
--   Model: sig nat
-- statement:
--   The Model construction uses the sig nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsObUNeZero.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsObUNeZero.lean#L30-L37

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsObUNeZero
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
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.Obs.Model
open GlobalTheory GlobalTheory.LBObs GlobalTheory.LBObs.Model
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R₀}

theorem GlobalTheory.LBObs.Model.sig_nat (L : Pre I π F) (α : Aug I π R₁) {σ : ∀ T, R₁ ⊗[R₀] F.obj T →+ L.B T} (hσ : ∀ T, α.IsSig (L.p T) (σ T))
    {T T' : C} (a : T ⟶ T') (y : R₁ ⊗[R₀] F.obj T) : σ T' (extHom R₁ (mp F a) y) = L.ρ a (σ T y) := by sorry
