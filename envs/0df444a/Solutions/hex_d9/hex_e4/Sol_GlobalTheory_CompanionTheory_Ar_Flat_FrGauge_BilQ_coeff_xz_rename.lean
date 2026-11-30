-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ.coeff_xz_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:40:15.300969+00:00
-- url     : https://prove2.me/submissions/d998a74c-a997-4c62-9a29-eb96b2055bda

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
import Definitions.hex_28.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubstitutionBilinearFormTransform
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {d d' : ℕ}
local notation "eX" => ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.eXv
local notation "eZ'" => ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.eZ
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
theorem _root_.solution (P Q : PS R 1 d) (a b : Fin d) :
    MvPowerSeries.coeff (Finsupp.single ((0 : Fin 2), a) 1 + Finsupp.single ((1 : Fin 2), b) 1)
        (MvPowerSeries.rename (eX d) P * MvPowerSeries.rename (eZ' d) Q) =
      MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), a) 1) P *
        MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), b) 1) Q := by
  classical
  have hA : ∀ u : Fin 2 × Fin d →₀ ℕ, u ((1 : Fin 2), b) ≠ 0 →
      MvPowerSeries.coeff u (MvPowerSeries.rename (eX d) P) = 0 := by
    intro u hu
    refine MvPowerSeries.coeff_rename_eq_zero _ _ ?_
    rintro ⟨w, hw⟩
    apply hu
    rw [← hw]
    refine Finsupp.mapDomain_notin_range _ _ ?_
    rintro ⟨⟨p, q⟩, hp⟩
    have h2 : (0 : Fin 2) = 1 := congrArg Prod.fst hp
    exact absurd h2 (by simp)
  have hB : ∀ v : Fin 2 × Fin d →₀ ℕ, v ((0 : Fin 2), a) ≠ 0 →
      MvPowerSeries.coeff v (MvPowerSeries.rename (eZ' d) Q) = 0 := by
    intro v hv
    refine MvPowerSeries.coeff_rename_eq_zero _ _ ?_
    rintro ⟨w, hw⟩
    apply hv
    rw [← hw]
    refine Finsupp.mapDomain_notin_range _ _ ?_
    rintro ⟨⟨p, q⟩, hp⟩
    have h2 : (1 : Fin 2) = 0 := congrArg Prod.fst hp
    exact absurd h2 (by simp)
  have hne : ((0 : Fin 2), a) ≠ ((1 : Fin 2), b) := fun e => absurd (congrArg Prod.fst e) (by simp)
  have e0 : Finsupp.single ((0 : Fin 2), a) 1 = Finsupp.embDomain (eX d) (Finsupp.single ((0 : Fin 1), a) 1) := by
    rw [Finsupp.embDomain_single]; rfl
  have e1 : Finsupp.single ((1 : Fin 2), b) 1 = Finsupp.embDomain (eZ' d) (Finsupp.single ((0 : Fin 1), b) 1) := by
    rw [Finsupp.embDomain_single]; rfl
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single
    (Finsupp.single ((0 : Fin 2), a) 1, Finsupp.single ((1 : Fin 2), b) 1)]
  · show MvPowerSeries.coeff (Finsupp.single ((0 : Fin 2), a) 1) _ * MvPowerSeries.coeff (Finsupp.single ((1 : Fin 2), b) 1) _ = _
    rw [e0, e1, MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_embDomain_rename]
  · rintro ⟨u, v⟩ huv hne'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    simp only at huv ⊢
    by_cases hu : u ((1 : Fin 2), b) = 0
    · by_cases hv : v ((0 : Fin 2), a) = 0
      · exfalso
        apply hne'
        have hv1 := DFunLike.congr_fun huv ((1 : Fin 2), b)
        have hu0 := DFunLike.congr_fun huv ((0 : Fin 2), a)
        simp only [Finsupp.add_apply, Finsupp.single_apply, hne, hne.symm, if_true, if_false, hu, hv] at hv1 hu0
        have hrest : ∀ t, t ≠ ((0 : Fin 2), a) → t ≠ ((1 : Fin 2), b) → u t = 0 ∧ v t = 0 := by
          intro t h0 h1
          have ht := DFunLike.congr_fun huv t
          simp only [Finsupp.add_apply, Finsupp.single_apply, Ne.symm h0, Ne.symm h1, if_false] at ht
          omega
        refine Prod.ext (Finsupp.ext fun t => ?_) (Finsupp.ext fun t => ?_)
        · by_cases h0 : t = ((0 : Fin 2), a)
          · subst h0; simp; omega
          by_cases h1 : t = ((1 : Fin 2), b)
          · subst h1; simp [Finsupp.single_apply, hne.symm, hu]
          simp [Finsupp.single_apply, Ne.symm h0, (hrest t h0 h1).1]
        · by_cases h1 : t = ((1 : Fin 2), b)
          · subst h1; simp; omega
          by_cases h0 : t = ((0 : Fin 2), a)
          · subst h0; simp [Finsupp.single_apply, hne, hv]
          simp [Finsupp.single_apply, Ne.symm h1, (hrest t h0 h1).2]
      · rw [hB v hv, mul_zero]
    · rw [hA u hu, zero_mul]
  · intro h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
    exact absurd rfl h
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
