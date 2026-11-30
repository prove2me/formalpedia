-- Prove2me | solution 1 for PositivityTheory.HtPt.Teich.glue_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:57:21.227362+00:00
-- url     : https://prove2.me/submissions/96f16d32-f027-44ed-964b-1464442df5c6

import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_52.hex_9b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfPowEqSelf
import Theorems.hex_5e.hex_c8.Thm_PositivityTheory_HtPt_Teich_eq_of_pow_eq_self
import Theorems.hex_32.hex_ff.Thm_PositivityTheory_HtPt_Teich_card_eq_zero
import Theorems.hex_76.hex_91.Thm_PositivityTheory_HtPt_Teich_exists_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Teich
namespace PositivityTheory.HtPt.Teich
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] (F : Type) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p] (ζ : O), IsPrimitiveRoot ζ (Fintype.card F - 1) → ∀ σ : F →+* IsLocalRing.ResidueField O, (∃! χ : F →*₀ O, ∀ a, IsLocalRing.residue O (χ a) = σ a) ∧ ∀ (σ' : F →+* IsLocalRing.ResidueField O) (χ χ' : F →*₀ O), (∀ a, σ' a = σ a ^ p) → (∀ a, IsLocalRing.residue O (χ a) = σ a) → (∀ a, IsLocalRing.residue O (χ' a) = σ' a) → ∀ a, χ' a = χ a ^ p := by
  intro O _ _ _ F _ _ p _ _ ζ hζ σ
  have hQ : ((Fintype.card F : ℕ) : IsLocalRing.ResidueField O) = 0 :=
    PositivityTheory.HtPt.Teich.card_eq_zero σ
  have huniq : ∀ {x y : O}, x ^ Fintype.card F = x → y ^ Fintype.card F = y →
      IsLocalRing.residue O x = IsLocalRing.residue O y → x = y :=
    fun hx hy h => PositivityTheory.HtPt.Teich.eq_of_pow_eq_self _ hQ hx hy h
  have hfixχ : ∀ (χ : F →*₀ O) (a : F), χ a ^ Fintype.card F = χ a := fun χ a => by
    rw [← map_pow, FiniteField.pow_card]
  refine ⟨?_, ?_⟩
  · choose L hL hLres using PositivityTheory.HtPt.Teich.exists_lift ζ hζ σ
    let χ : F →*₀ O :=
      { toFun := L
        map_zero' := huniq (hL 0) (zero_pow Fintype.card_ne_zero) (by rw [hLres, map_zero, map_zero])
        map_one' := huniq (hL 1) (one_pow _) (by rw [hLres, map_one, map_one])
        map_mul' := fun a b => huniq (hL (a * b)) (by rw [mul_pow, hL a, hL b])
          (by rw [hLres, map_mul, map_mul, hLres, hLres]) }
    refine ⟨χ, hLres, fun χ' hχ' => ?_⟩
    exact MonoidWithZeroHom.ext fun a => huniq (hfixχ χ' a) (hL a) ((hχ' a).trans (hLres a).symm)
  · intro σ' χ χ' hσ' hχ hχ' a
    refine huniq (hfixχ χ' a) (by rw [← pow_mul, mul_comm p, pow_mul, hfixχ χ a]) ?_
    rw [hχ', hσ', map_pow, hχ]
end PositivityTheory.HtPt.Teich
