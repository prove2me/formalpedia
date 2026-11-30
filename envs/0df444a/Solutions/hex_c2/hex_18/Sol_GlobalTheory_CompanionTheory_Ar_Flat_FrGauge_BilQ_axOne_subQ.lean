-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ.axOne_subQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:10:24.72415+00:00
-- url     : https://prove2.me/submissions/edbfc506-02ba-4c3b-a4fd-5631ae5aa81e

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
import Definitions.hex_28.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubstitutionBilinearFormTransform
import Theorems.hex_56.hex_a1.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_subst_zero__5cd8cfb12a77
import Theorems.hex_46.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_ev_subQ_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution {Qs : Fin d' → PS R 1 d} (hQ : ∀ i, MvPowerSeries.constantCoeff (Qs i) = 0)
    {f : PS R 2 d'} (hf : AxOne f) : AxOne (subQ Qs f) := by
  have hq : MvPowerSeries.HasSubst (fun q : Fin 1 × Fin d' => Qs q.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun q => hQ q.2
  have hz : ∀ i, MvPowerSeries.subst (fun q : Fin 1 × Fin d => (0 : PS R 1 d)) (Qs i) =
      MvPowerSeries.subst (fun q : Fin 1 × Fin d' => Qs q.2) (0 : PS R 1 d') := fun i => by
    rw [subst_zero' hq]
    exact MvPowerSeries.subst_zero_of_constantCoeff_zero (hQ i)
  have hx : ∀ i, MvPowerSeries.subst (fun q : Fin 1 × Fin d => pt R d 0 q.2) (Qs i) =
      MvPowerSeries.subst (fun q : Fin 1 × Fin d' => Qs q.2) (pt R d' 0 i) := fun i => by
    have e : (fun q : Fin 1 × Fin d => pt R d 0 q.2) = MvPowerSeries.X := by
      funext q
      obtain ⟨u, l⟩ := q
      fin_cases u
      rfl
    rw [e, MvPowerSeries.subst_self]
    show _ = MvPowerSeries.subst _ (MvPowerSeries.X ((0 : Fin 1), i) : PS R 1 d')
    rw [MvPowerSeries.subst_X hq]
    rfl
  have c0 : ∀ {n : ℕ} (i : Fin n), MvPowerSeries.constantCoeff (pt R (n := 1) n 0 i) = 0 := fun i =>
    MvPowerSeries.constantCoeff_X _
  constructor
  · refine ev_subQ_eq_one hQ _ _ ?_ ?_ ?_ hf.1
    · intro j i; fin_cases j
      · exact map_zero _
      · exact c0 i
    · intro j i; fin_cases j
      · exact map_zero _
      · exact c0 i
    · intro j i; fin_cases j
      · exact hz i
      · exact hx i
  · refine ev_subQ_eq_one hQ _ _ ?_ ?_ ?_ hf.2
    · intro j i; fin_cases j
      · exact c0 i
      · exact map_zero _
    · intro j i; fin_cases j
      · exact c0 i
      · exact map_zero _
    · intro j i; fin_cases j
      · exact hx i
      · exact hz i
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
