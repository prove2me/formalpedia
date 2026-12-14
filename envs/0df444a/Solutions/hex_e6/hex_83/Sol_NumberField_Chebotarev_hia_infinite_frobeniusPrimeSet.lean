-- Prove2me | solution 1 for NumberField.Chebotarev.hia_infinite_frobeniusPrimeSet
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:00:59.576287+00:00
-- url     : https://prove2.me/submissions/774e907d-0df0-4c09-80f5-50f6f7b6dc27

import Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity
import Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet
import Mathlib.Topology.Algebra.Order.Field
import Definitions.hex_54.hex_16.Def_FourCubesMinimum_ChebotarevBridge

set_option autoImplicit false


section

open Filter IsDedekindDomain
open scoped NumberField Topology Pointwise

namespace NumberField.Chebotarev

universe u



private theorem primeCount_eq_card {K : Type u} [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) [DecidablePred (· ∈ S)] (x : ℝ) :
    TauCeti.primeCount K S x = ((TauCeti.primesLE K x).filter (· ∈ S)).card := by
  unfold TauCeti.primeCount TauCeti.primeSummatory TauCeti.summatory
  simp [Set.indicator_apply, Finset.sum_boole]

theorem _root_.solution (K L : Type u) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] [DensityInputs K]
    (C : ConjClasses (L ≃ₐ[K] L)) : (frobeniusPrimeSet K L C).Infinite := by
  classical
  let S := frobeniusPrimeSet K L C
  intro hS
  have hCount := DensityInputs.primeCount_unbounded (K := K)
  have hDensity := DensityInputs.frobenius_density (K := K) L C
  have hlarge : ∀ᶠ x in atTop, 0 ≤ TauCeti.primeCount K Set.univ x :=
    hCount.eventually_ge_atTop 0
  have hn (x : ℝ) : 0 ≤ TauCeti.primeCount K S x := by
    rw [primeCount_eq_card]
    positivity
  have hb (x : ℝ) : TauCeti.primeCount K S x ≤ hS.toFinset.card := by
    rw [primeCount_eq_card]
    exact_mod_cast Finset.card_le_card fun _ h =>
      hS.mem_toFinset.mpr (Finset.mem_filter.mp h).2
  have hzero : Tendsto (fun x : ℝ => TauCeti.primeCount K S x /
      TauCeti.primeCount K Set.univ x) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun x => (hS.toFinset.card : ℝ) / TauCeti.primeCount K Set.univ x)
    · filter_upwards [hlarge] with x hx using div_nonneg (hn x) hx
    · filter_upwards [hlarge] with x hx using div_le_div_of_nonneg_right (hb x) hx
    · exact tendsto_const_nhds.div_atTop hCount
  have hEq := tendsto_nhds_unique hDensity hzero
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  haveI : Nonempty (ConjClasses.mk σ).carrier := ⟨⟨σ, ConjClasses.mem_carrier_mk⟩⟩
  have hpos : 0 < (Nat.card (ConjClasses.mk σ).carrier : ℝ) / Nat.card (L ≃ₐ[K] L) :=
    div_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)
  exact hpos.ne' hEq



end NumberField.Chebotarev
end
