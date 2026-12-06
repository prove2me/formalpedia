-- Prove2me | solution 1 for GlobalTheory.TorsionAnyChar.exists_qkToAkU
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:35:07.24276+00:00
-- url     : https://prove2.me/submissions/69e72db7-0b88-4a00-b4f2-7db4f287c545

import Mathlib
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicSumSectionsOfFiniteSumsOnThickenings
import Definitions.hex_d1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProductOfSectionsExpandsToConvolution
import Definitions.hex_07.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HeckeOperatorMultiplicativeOnSectionProducts
import Definitions.hex_da.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAutomorphismInducingFrobeniusAllDegrees
import Definitions.hex_72.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOneOfFiniteOrderOfFixThreeTorsion
import Definitions.hex_32.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InducedFrobeniusCompUniqueOrigin
import Definitions.hex_57.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsInducedTranslationFrobeniusOnSections
import Definitions.hex_2d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InducesFrobeniusOnSectionsTranslationIffImage
import Definitions.hex_85.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DimEqRankAddDim
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardQuotientKTorsionPairs
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderAny
import Theorems.hex_0f.hex_6d.Thm_GlobalTheory_InducedTranslation_eq_pow_of_rel
import Theorems.hex_54.hex_da.Thm_GlobalTheory_TorsionAnyChar_cardQk_any
import Theorems.hex_30.hex_52.Thm_GlobalTheory_TorsionAnyChar_dimEq_any
import Theorems.hex_c6.hex_bf.Thm_GlobalTheory_TorsionAnyChar_existsAut_any
import Theorems.hex_89.hex_84.Thm_GlobalTheory_TorsionAnyChar_exists_odd_prime_ne_zero
import Theorems.hex_a1.hex_ab.Thm_GlobalTheory_TorsionAnyChar_exists_pow_eq_translT_any
import Theorems.hex_84.hex_5c.Thm_GlobalTheory_TorsionAnyChar_gtOnto_any
import Theorems.hex_80.hex_c3.Thm_GlobalTheory_TorsionAnyChar_indAtComp_any
import Theorems.hex_5a.hex_9f.Thm_GlobalTheory_TorsionAnyChar_indAtTransl_any
import Theorems.hex_89.hex_f1.Thm_GlobalTheory_TorsionImage_qkToAkU_unique
import Theorems.hex_d9.hex_0a.Thm_GlobalTheory_TorsionMapInj_qkToAk_injective
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
namespace GlobalTheory.TorsionAnyChar
section
open GlobalTheory.InducedTranslation
theorem existsTransl_any :
    LL → AnyUF fun {R} _ _ {I} {D} {A} {G} _ _ U F _ _ => ∀ (k : ℕ), 1 ≤ k → ∀ p : QkPt D.toPre F k, ∃ x : TFK (R := R) F ⟶ A.A, ∀ (n N : ℕ), 1 ≤ n → N = k * n → ∀ q : QkPt D.toPre F N, q.y = n • p.y → q.g = p.g → IndAt U.toUnifPre F N q (translT A.A x) := by
  intro hL R _ _ I hR D A G _ _ hG U F _ _ _ k hk p
  obtain ⟨M, hMp, hM, hMF⟩ := exists_odd_prime_ne_zero F
  have hcard := (hL.1.mulN _ A M (by omega)).2.2.2.2 F (jFK (R := R) F) hMF
  have : Finite {x : Over.mk (jFK (R := R) F) ⟶ A.A // x ^ M = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  obtain ⟨m, hm4, hm⟩ : ∃ m, 4 ≤ m ∧
      Nat.card (Equiv.Perm {x : Over.mk (jFK (R := R) F) ⟶ A.A // x ^ M = 1}) ∣ m :=
    ⟨4 * _, Nat.le_mul_of_pos_right _ Nat.card_pos, Dvd.intro_left _ rfl⟩
  have hN : 4 ≤ k * m := hm4.trans (Nat.le_mul_of_pos_left _ hk)
  obtain ⟨g', hg'⟩ := (gtOnto_any hL R I hR D F).2.1 m (by omega) p.g
  obtain ⟨ψ, hψ⟩ := existsAut_any hL R I hR D A G hG U F k hk p
  obtain ⟨τ, q, h1, hord, e⟩ := eq_pow_of_rel D.tau_bimult p g' hg'
    (E := CategoryTheory.End (TFK (R := R) F ⊗ A.A)) (IndAt U.toUnifPre F (k * m))
    (fun a b c s t hs => by
      obtain ⟨c₁, c₂, c₃, c₄⟩ := indAtComp_any hL R I hR D A G hG U F (k * m) (by omega) a b c s t hs
      exact ⟨c₁, c₂, c₃ hN, c₄⟩)
    (fun q => by
      obtain ⟨χ, hχ⟩ := existsAut_any hL R I hR D A G hG U F (k * m) (by omega) q
      exact ⟨χ.hom, hχ 1 (k * m) le_rfl (_root_.mul_one _).symm q (one_nsmul _).symm rfl⟩)
    ψ.hom (hψ m _ (by omega) rfl)
  obtain ⟨x, hx⟩ := exists_pow_eq_translT_any hL A hMp hM hMF (jFK (R := R) F) τ h1.1 (by omega : 1 ≤ k * m) hord hm
  have e' : ψ.hom = translT A.A x := e.trans hx
  refine ⟨x, ?_⟩
  rw [← e']
  exact hψ
end
end GlobalTheory.TorsionAnyChar
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.TorsionAnyChar
theorem solution : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R), AdmBase R I → ∀ (D : DegData R I) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (U : Unif I D A G) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (k : ℕ), (k : F) ≠ 0 → ∀ x : TFK (R := R) F ⟶ A.A, x ^ k = 1 → ∃ p : QkPt D.toPre F k, QkToAkU U.toUnifPre F k p x := by
  intro R _ _ I hI D A G _ _ hG U F _ _ _ k hkF
  have hL := GlobalTheory.firstFiveLaws
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact hkF Nat.cast_zero)
  have hqk := indAtTransl_any hL R I hI D A G hG U F k hk
  have hcomp := indAtComp_any hL R I hI D A G hG U F k hk
  have huniq := GlobalTheory.TorsionImage.qkToAkU_unique hL.1 hL.2.1 R I hI D A G hG U F k hk
  have hinj := GlobalTheory.TorsionMapInj.qkToAk_injective hL.1 hL.2.1 R I hI D A G hG U F k hk
  have hex : ∀ p : QkPt D.toPre F k, ∃ x, QkToAkU U.toUnifPre F k p x := fun p => by
    obtain ⟨x, hx⟩ := existsTransl_any hL R I hI D A G hG U F k hk p
    exact ⟨x, (hqk p x).1 (hx 1 k le_rfl (mul_one k).symm p (one_smul _ _).symm rfl)⟩
  choose f hf using hex
  have hwd : ∀ p p', QkPt.Equiv D.toPre F p p' → f p = f p' := fun p p' h =>
    huniq p' _ _ ((hqk _ _).1 ((hcomp p p' p' _ (𝟙 _) ((hqk _ _).2 (hf p))).2.1 h)) (hf p')
  have hpow : ∀ p, f p ^ k = 1 := fun p => by
    obtain ⟨w, hw⟩ := U.ext
    exact (hf p w hw).1
  have hA := (hL.1.mulN _ A k hk).2.2.2.2 F (jFK (R := R) F) hkF
  have hQ := cardQk_any hL R I hI D F k hkF
  have hd := dimEq_any hL R I hI D A G hG U
  let φ : Quot (QkPt.Equiv D.toPre F (k := k)) → {x : TFK (R := R) F ⟶ A.A // x ^ k = 1} :=
    Quot.lift (fun p => ⟨f p, hpow p⟩) (fun p p' h => Subtype.ext (hwd p p' h))
  have hφ : Function.Injective φ := by
    rintro ⟨p⟩ ⟨p'⟩ h
    have h' : f p = f p' := congrArg Subtype.val h
    exact Quot.sound (hinj p p' (f p) (hf p) (h' ▸ hf p'))
  haveI : Finite {x : TFK (R := R) F ⟶ A.A // x ^ k = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hA]; positivity)
  have hb : Function.Bijective φ := hφ.bijective_of_nat_card_le (by rw [hA, hQ, hd])
  intro x hx
  obtain ⟨⟨p⟩, hp⟩ := hb.2 ⟨x, hx⟩
  obtain rfl : f p = x := congrArg Subtype.val hp
  exact ⟨p, hf p⟩
