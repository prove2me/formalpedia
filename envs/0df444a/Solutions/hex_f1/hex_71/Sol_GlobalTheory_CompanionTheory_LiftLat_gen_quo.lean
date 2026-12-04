-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LiftLat.gen_quo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:33:42.788973+00:00
-- url     : https://prove2.me/submissions/9406cbc5-eb94-4135-945a-7cd6aa3f0063

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsionStatement
import Definitions.hex_25.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparisonStatement
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
import Theorems.hex_bf.hex_30.Thm_GlobalTheory_CompanionTheory_LiftLat_gen
import Theorems.hex_d5.hex_60.Thm_GlobalTheory_CompanionTheory_LiftLat_sqMk_eq_zero
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftLat
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.LiftLat
theorem _root_.solution (c : R) (a₀ br : IdF A) (ha₀ : ∀ T, a₀.S T = ⊤) (b : ℕ → IdF A) (hle : ∀ n T, br.S T ≤ (b n).S T)
    (hb : ∀ n T, (b (n + 1)).S T ≤ (b n).S T)
    (hmem : ∀ n T (x : A.obj T), x ∈ (b n).S T ↔ ∃ y : A.obj T, x - c ^ n • y ∈ br.S T)
    (htors : ∀ T (x : A.obj T), c • x ∈ br.S T → x ∈ br.S T) (j k : ℕ)
    (h1 : ∀ (x : CH.H (sq a₀ br) (j + 1)) (n : ℕ), c ^ n • x = 0 → c ^ k • x = 0)
    (h2 : ∀ x : CH.H (sq a₀ br) j, (∀ n : ℕ, ∃ y, x = c ^ n • y) → c ^ k • x = 0)
    (h3 : ∀ x : ℕ → CH.H (sq a₀ br) j, (∀ n, ∃ y, x (n + 1) - x n = c ^ n • y) →
      ∃ z : CH.H (sq a₀ br) j, ∀ n, ∃ y, z - c ^ k • x n = c ^ n • y)
    (z : CH.H (sq a₀ br) j)
    (hz : ∀ n, (sqLe (a' := IdF.top A) (fun T => le_top) (hle n)).pull j z = 0) : c ^ k • z = 0 := by
  refine (gen (G := fun n => sq (IdF.top A) (b n)) c (fun n => sqLe (a' := IdF.top A) (fun T => le_top) (hle n))
    (fun n => sqLe (fun _ => le_rfl) (hb n)) (fun n T => (sqLe (a' := IdF.top A) (fun T => le_top) (hle n)).τ T)
    (fun n T => (sqLe (fun _ => le_rfl) (hb n)).τ T) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_ ?_ ?_ ?_ j k h1 h2 h3).2 z hz
  · intro n T x
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  · intro n T y
    obtain ⟨y, hy⟩ := y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨sqMk a₀ br x (by rw [ha₀]; trivial), rfl⟩
  · intro n T x
    obtain ⟨x, hx⟩ := x
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    have e1 : (sqLe (a' := IdF.top A) (fun T => le_top) (hle n)).τ T ⟨Ideal.Quotient.mk _ w, hx⟩ = 0 ↔ w ∈ (b n).S T :=
      sqMk_eq_zero (IdF.top A) (b n) w trivial
    refine e1.trans ((hmem n T w).trans ⟨?_, ?_⟩)
    · rintro ⟨y, hy⟩
      refine ⟨sqMk a₀ br y (by rw [ha₀]; trivial), Subtype.ext ?_⟩
      exact Ideal.Quotient.eq.2 hy
    · rintro ⟨⟨y, hy⟩, h⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨y, Ideal.Quotient.eq.1 (congrArg Subtype.val h)⟩
  · intro T x hx
    obtain ⟨x, hx'⟩ := x
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    have e2 : (Ideal.Quotient.mk (br.S T) (c • w)) = 0 := congrArg Subtype.val hx
    have e3 := htors T w (Ideal.Quotient.eq_zero_iff_mem.1 e2)
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 e3)
end GlobalTheory.CompanionTheory.LiftLat
