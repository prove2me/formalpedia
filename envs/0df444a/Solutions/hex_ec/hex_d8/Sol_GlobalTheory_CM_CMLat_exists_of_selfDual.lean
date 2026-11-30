-- Prove2me | solution 1 for GlobalTheory.CM.CMLat.exists_of_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:53:08.744973+00:00
-- url     : https://prove2.me/submissions/82e0bc0c-79b5-43fc-89ce-856b4679d663

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_e1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsIsKroneckerCharOfDiscr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Theorems.hex_25.hex_cc.Thm_GlobalTheory_CM_CMLat_exists_of_rank_one
import Theorems.hex_d2.hex_83.Thm_GlobalTheory_CM_CyclotomicTwentyEight_exists_datum
import Theorems.hex_b0.hex_f4.Thm_GlobalTheory_PrincipalDatum_exists_datum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]
open GlobalTheory.CM.CMLat
variable {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} {hP : IsPeriod D ty Pe} {p q : ℕ}
namespace GlobalTheory.CM.CMLat
theorem _root_.solution (𝔞 : Submodule (𝓞 E) E) (hfg : 𝔞.FG) (hne : 𝔞 ≠ ⊥)
    (hd : ∀ y : E, y ∈ 𝔞 ↔ ∀ x ∈ 𝔞, ∃ n : ℤ, Algebra.trace ℚ E (x * IsCMField.complexConj E y / (H.rt : E)) = n) :
    ∃ (D : Datum H) (_ : D.La ≃ₗ[𝓞 E] 𝔞) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Pe : D.La →+ (Fin g → ℂ))
      (hP : IsPeriod D ty Pe) (Z : CMLat hP D.p D.q), D.p = 1 ∧ D.q = 0 ∧ IsTypeFn H D.p D.q ty ∧
      ∀ j, Function.Injective (Z.f j) ∧ Z.hh j = 1 := by
  obtain ⟨D, e, hp, hq, -⟩ := PrincipalDatum.exists_datum E H 𝔞 hfg hne hd
  obtain ⟨g, ty, Pe, hP, Z, h₁, -, h₂⟩ := exists_of_rank_one D (by omega)
  exact ⟨D, e, g, ty, Pe, hP, Z, hp, hq, h₁, h₂⟩
end GlobalTheory.CM.CMLat
