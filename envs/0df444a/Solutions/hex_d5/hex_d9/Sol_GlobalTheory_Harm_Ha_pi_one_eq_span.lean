-- Prove2me | solution 1 for GlobalTheory.Harm.Ha_pi_one_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:36:16.533919+00:00
-- url     : https://prove2.me/submissions/bc563905-7fee-4c32-9d00-e218a7eb1c85

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_7c.hex_56.Thm_GlobalTheory_Harm_span_map_rowHighest
import Theorems.hex_ba.hex_f6.Thm_GlobalTheory_Harm_Ha_pi_one_eq_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix NumberField
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open GlobalTheory GlobalTheory.Harm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {K : Type*} [Field K]
  {T : Type*} {p q n : ℕ}
variable (τ : T → E →+* K) {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
  {Λ Λ' : Submodule (𝓞 E) (Fin n → E)} {P : Poly K T p q (Fin n)}
variable [NumberField K]
variable (c c')
namespace GlobalTheory.Harm
theorem _root_.solution :
    Ha τ c c' (Submodule.pi Set.univ fun _ : Fin n => (1 : Submodule (𝓞 E) E)) =
      Submodule.span (𝓞 K) (MvPolynomial.map (Int.castRingHom K) ''
        (rowHighest ℤ (κ := Fin n) c c' : Set (Poly ℤ T p q (Fin n)))) := by
  rw [Ha_pi_one_eq_map, ← span_map_rowHighest ℤ (𝓞 K), Submodule.map_span, Set.image_image]
  congr 2
  funext P
  change MvPolynomial.map (algebraMap (𝓞 K) K) _ = _
  rw [MvPolynomial.map_map]
  congr 2
end GlobalTheory.Harm
