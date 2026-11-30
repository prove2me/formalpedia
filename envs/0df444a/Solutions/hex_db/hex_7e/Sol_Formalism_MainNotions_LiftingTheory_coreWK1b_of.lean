-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.coreWK1b_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:47:57.280783+00:00
-- url     : https://prove2.me/submissions/bed60ddd-bf0a-4d30-b881-0700fe5ad37f

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_6d.hex_99.Thm_Formalism_MainNotions_LiftingTheory_coreWK1a_of
import Theorems.hex_e7.hex_e6.Thm_Formalism_MainNotions_LiftingTheory_exists_invariant_ratio
import Theorems.hex_5b.hex_7a.Thm_Formalism_MainNotions_LiftingTheory_gamma_sub_mod_change_unit
import Theorems.hex_12.hex_af.Thm_Formalism_MainNotions_LiftingTheory_gamma_uniformizer_power_eq
import Theorems.hex_d7.hex_23.Thm_Formalism_MainNotions_LiftingTheory_kills_of_kills_invariants
import Theorems.hex_f7.hex_b8.Thm_Formalism_MainNotions_LiftingTheory_isUnit_natCast_of_lt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_54.hex_70.Thm_Formalism_RepresentationBoundsCohomology_N2_lagrange_and_w_all
import Theorems.hex_ad.hex_be.Thm_Formalism_WindowSums_arc_ZpowVal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.RepresentationBoundsCohomology.N2 (GBase GPair lagrange_and_w_all)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (hp : PD.p = ℓ) (z : ℤ_[ℓ]ˣ)
    (hz : algebraMap ℤ_[ℓ] O (z : ℤ_[ℓ]) = (W.χΓ W.gam : O))
    (hv : PadicInt.valuation ((z : ℤ_[ℓ]) - 1) = W.s) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (h3 : Formalism.MainNotions.DeltaInvariantLattices.WachLatticeLengthLemma W) (e : ℕ) (hK : IntermediateUnramifiedOdd W e) {T₁ T₂ : LocLat G Qp LL O}
    (F : LatHom T₁.L T₂.L) (Mi hi : ZMod n → ℕ) (hS : Sur W F) (hJ : JumpsLet W T₁ Mi hi)
    (i : ZMod n) :
    Kills W F i (lp W (2 * ⌈((e * Hmax n Mi hi : ℕ) : ℝ) / ((PD.p : ℝ) - 1)⌉₊ +
      padicValNat PD.p (2 * ⌈((e * Hmax n Mi hi : ℕ) : ℝ) / ((PD.p : ℝ) - 1)⌉₊).factorial)) := by
  subst hp
  have hK' := hK
  obtain ⟨hs, h2, he⟩ := hK
  obtain ⟨hcard, ⟨π₁, E₁, hr₁, hm₁⟩, -⟩ := h9 T₁ hS.1 hs h2
  obtain ⟨-, ⟨π₂, E₂, hr₂, hm₂⟩, -⟩ := h9 T₂ hS.2.1 hs h2
  rw [he] at hcard hr₁ hr₂
  set s' := (PD.p - 1) / e with hs'
  have hpos : 0 < s' := by
    rw [← hcard]
    exact Finset.card_pos.2 ⟨1, (W.DelF_def 1).2 ⟨1, one_pos, one_pow 1⟩⟩
  have hlt : s' < PD.p := lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt PD.hp.pos one_pos)
  obtain ⟨cu, hcu⟩ := isUnit_natCast_of_lt (ℓ := PD.p) s' hpos hlt
  have hc : algebraMap ℤ_[PD.p] O ((cu⁻¹ : ℤ_[PD.p]ˣ) : ℤ_[PD.p]) * (W.DelF.card : O) = 1 := by
    rw [hcard, ← map_natCast (algebraMap ℤ_[PD.p] O), ← hcu, ← map_mul, Units.inv_mul, map_one]
  obtain ⟨w₁, e₁⟩ := hr₁.2.2.1
  obtain ⟨w₂, e₂⟩ := hr₂.2.2.1
  obtain ⟨c', hc', ec⟩ := exists_invariant_ratio W s' π₂ π₁ hr₂.1 hr₁.1 w₂ w₁ e₂ e₁
  have hm₂' := gamma_sub_mod_change_unit W T₂ π₂ π₁ c' hc' ec hm₂.2
  obtain ⟨t, ht, hγ⟩ := gamma_uniformizer_power_eq W e s' hpos.ne' π₁ E₁ hr₁
  have hu : algebraMap ℤ_[PD.p] O (((z ^ s' : ℤ_[PD.p]ˣ)) : ℤ_[PD.p]) =
      ((uγ W : Oˣ) : O) ^ s' := by
    rw [Units.val_pow_eq_pow_val, map_pow, hz]
    rfl
  rw [← hu] at hγ
  have hval : PadicInt.valuation (((z ^ s' : ℤ_[PD.p]ˣ) : ℤ_[PD.p]) - 1) = 1 := by
    have h := (Formalism.WindowSums.arc_ZpowVal PD.p z 1 le_rfl (fun h => absurd h h2) (by rw [hv, hs])
      (s' : ℤ) (by exact_mod_cast hpos.ne')).2
    rw [zpow_natCast] at h
    rw [h, padicValInt.of_nat, padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hpos hlt)]
  have hKa := coreWK1a_of W h9 h3 e hK' F Mi hi hS hJ i π₁ w₁ e₁
  set a := ⌈((e * Hmax n Mi hi : ℕ) : ℝ) / ((PD.p : ℝ) - 1)⌉₊ with ha
  have R := lagrange_and_w_all.2.2.1 PD.p ↥W.AΔ _ (DZ PD.p W T₂)
    (wk1Pair W π₁ t hr₁.1 ht (z ^ s') hγ w₁ s' e₁ _ hc F hS.1 hS.2.1 i hm₁.2 hm₂') 1 a le_rfl
    (fun h => absurd h h2) hval
    (fun x hx => ⟨hKa x hx.1 hx.2, ((wk1Sub W T₂ (W.Nl T₂ i)).smul_mem _ hx).2⟩)
  have hE : Formalism.RepresentationBoundsCohomology.N2.eWB PD.p a 1 = 2 * a + padicValNat PD.p (2 * a).factorial := by
    unfold Formalism.RepresentationBoundsCohomology.N2.eWB
    rw [mul_one]
  rw [hE] at R
  obtain ⟨r, b, hb, hgen, -⟩ := hm₂.1
  exact kills_of_kills_invariants W F i r b hb (fun x hx => (hgen x hx).exists) _
    (fun y hy hΔ => (R y ⟨hy, hΔ⟩).1)
end Formalism.MainNotions.LiftingTheory
