-- Prove2me | solution 1 for PositivityTheory.Xgn.SequenceDifferentials.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:00:22.363774+00:00
-- url     : https://prove2.me/submissions/d1ba3eb6-bf6d-47ed-bf29-13125db91c75

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_af.hex_10.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceDifferentialsExist
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceDifferentials
namespace PositivityTheory.Xgn.SequenceDifferentials
theorem _root_.solution (E : Type) [Field E] [NumberField E] (Ω : Type) [Field Ω] (p : ℕ) [hpp : Fact p.Prime]
    (hp : ¬ (p : ℤ) ∣ NumberField.discr E) (A : Type) [CommRing A] [Algebra A Ω] [IsIntegralClosure A ℤ Ω]
    (m : Ideal A) [m.IsPrime] (hm : (p : A) ∈ m) (O : Type) [CommRing O] [IsLocalRing O] [Algebra A O]
    [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω] (σ : E →+* Ω) :
    (∀ a : 𝓞 E, ∃ o : O, algebraMap O Ω o = σ (a : E)) ∧
      ∃ x ∈ differentIdeal ℤ (𝓞 E), ∃ o : O, algebraMap O Ω o * σ (x : E) = 1 := by
  refine ⟨fun a => ?_, ?_⟩
  · have h1 : IsIntegral ℤ (σ (a : E)) :=
      (RingOfIntegers.isIntegral_coe a).map σ.toIntAlgHom
    obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff (A := A)).1 h1
    exact ⟨algebraMap A O b, by rw [← IsScalarTower.algebraMap_apply, hb]⟩
  · set n : ℕ := (NumberField.discr E).natAbs with hn
    have hx : ((n : ℕ) : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E) := by
      rw [hn, ← NumberField.absNorm_differentIdeal E (𝓞 E)]
      exact Ideal.absNorm_mem _
    have hpn : ¬ p ∣ n := fun h => hp (Int.natCast_dvd.2 h)
    have hnm : ((n : ℕ) : A) ∉ m := by
      intro h
      have hc : IsCoprime (p : A) (n : A) := Nat.Coprime.cast ((Nat.Prime.coprime_iff_not_dvd hpp.out).2 hpn)
      obtain ⟨u, v, huv⟩ := hc
      exact Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one m).2
        (huv ▸ m.add_mem (m.mul_mem_left u hm) (m.mul_mem_left v h)))
    have hu : IsUnit (algebraMap A O (n : A)) :=
      IsLocalization.map_units O (⟨(n : A), hnm⟩ : m.primeCompl)
    obtain ⟨o, ho⟩ := hu.exists_left_inv
    refine ⟨(n : 𝓞 E), hx, o, ?_⟩
    have h2 := congrArg (algebraMap O Ω) ho
    simp only [map_mul, map_natCast, map_one] at h2
    have h3 : σ (((n : ℕ) : 𝓞 E) : E) = (n : Ω) := by simp
    rw [h3, h2]
end PositivityTheory.Xgn.SequenceDifferentials
