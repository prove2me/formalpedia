-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesBasis.fl_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:43.640222+00:00
-- url     : https://prove2.me/submissions/f14cf231-b788-419c-961f-7f1b066eeaed

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Theorems.hex_7e.hex_1c.Thm_GlobalTheory_CompanionTheory_ReesBasis_diag
import Theorems.hex_30.hex_99.Thm_GlobalTheory_CompanionTheory_ReesBasis_fl_fix
import Theorems.hex_0b.hex_69.Thm_GlobalTheory_CompanionTheory_ReesBasis_solve
import Theorems.hex_a9.hex_dd.Thm_CrystallineSemistableComparison_B_Flt_X_smul_succ
import Theorems.hex_5a.hex_6e.Thm_CrystallineSemistableComparison_B_Flt_X_smul_zero
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesBasis
open scoped Classical
variable {Λ : Type} [CommRing Λ] {C : Type 1} [Category.{0} C] {F : C ⥤ ModuleCat.{0} Λ} (Φ : Flt F)
  {T₁ T₂ : C} {ι : Type} (e : (ι →₀ F.obj T₁) ≃ₗ[Λ] F.obj T₂)
  (he : ∀ r z, e z ∈ (Φ.S r).S T₂ ↔ ∀ a, z a ∈ (Φ.S r).S T₁)
namespace GlobalTheory.CompanionTheory.ReesBasis
theorem _root_.solution {φ₂ : T₂ ⟶ T₂} {φ₁ : T₁ ⟶ T₁} {c : ι → Λ} {p : ι → Prop}
    (hd : ∀ a m, (F.map φ₂).hom (e (Finsupp.single a m)) = e (Finsupp.single a (c a • (F.map φ₁).hom m)))
    (hs : ∀ a, p a → ∀ r, ∀ x ∈ (Φ.S r).S T₁, ∃ y ∈ (Φ.S (r + 1)).S T₁,
      c a • (F.map φ₁).hom y - y = Φ.μ • x)
    (x : Φ.Pr T₂) (hx : fl Φ e he p x = x) :
    ∃ y, fl Φ e he p y = y ∧ Φ.prMap φ₂ y - y = (X : ℤ[X]) • x := by
  have h := fun r => solve Φ hs r (e.symm (x r).1) (coord_mem Φ e he r _ (x r).2)
    (fun a ha => fl_fix Φ e he hx r a ha)
  choose u hu hu0 hu1 using h
  let y : Φ.Pr T₂ := fun r => match r with
    | 0 => 0
    | r + 1 => ⟨e (u r), (he _ _).2 (hu r)⟩
  refine ⟨y, ?_, ?_⟩
  · funext r
    cases r with
    | zero => exact Subtype.ext (show e (Finsupp.filter p (e.symm (0 : F.obj T₂))) = 0 by simp [Finsupp.filter_zero])
    | succ n =>
      refine Subtype.ext (show e (Finsupp.filter p (e.symm (e (u n)))) = e (u n) from ?_)
      rw [e.symm_apply_apply]
      congr 1
      ext a
      by_cases ha : p a
      · rw [Finsupp.filter_apply_pos _ _ ha]
      · rw [Finsupp.filter_apply_neg _ _ ha, hu0 n a ha]
  · funext r
    cases r with
    | zero =>
      rw [Flt.X_smul_zero]
      exact Subtype.ext (show (F.map φ₂).hom (0 : F.obj T₂) - 0 = 0 by simp)
    | succ n =>
      refine Subtype.ext ?_
      rw [Flt.X_smul_succ]
      refine (show (F.map φ₂).hom (e (u n)) - e (u n) = Φ.μ • (x n).1 from ?_)
      apply e.symm.injective
      ext a
      have := hu1 n a
      rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, diag e hd, e.symm_apply_apply]
      exact this
end GlobalTheory.CompanionTheory.ReesBasis
