-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.gaussianBase_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:30:22.949481+00:00
-- url     : https://prove2.me/submissions/6280317f-4d5b-40d5-aa4b-facce35e6316

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_f5.hex_c8.Thm_Auto_aux_dominatingGaussianTerm_memW0
public import Theorems.hex_a7.hex_26.Thm_Auto_aux_gammaGaussian_memW0
public import Theorems.hex_2e.hex_55.Thm_Auto_fintype_plane_product_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) (j : ℤ) :
    MemW0 (gaussianBase γ i ι w b m j) := by
  let A : Fin γ.k → RealPlane → ℝ := fun q =>
    if q < i then gammaGaussian γ q j else if q = i then
      aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j
    else gammaGaussian γ q (j - 1)
  have hA (q : Fin γ.k) : MemW0 (A q) := by
    by_cases hlt : q < i
    · simpa [A, hlt] using aux_gammaGaussian_memW0 γ q j
    by_cases hqi : q = i
    · subst q
      simpa [A, hlt] using aux_dominatingGaussianTerm_memW0
        (w.scales b m) (w.scales_in_A b hb m) (w.orientation b) j
    · simpa [A, hlt, hqi] using aux_gammaGaussian_memW0 γ q (j - 1)
  have hprod : MemW0 (fun x : RealVector γ.k × RealVector γ.k =>
      ∏ q, A q (x.1 q, x.2 q)) :=
    fintype_plane_product_memW0 γ.k A hA
  convert hprod using 1
  funext x
  have hfactor (a b c : Fin γ.k → ℝ) :
      (∏ q, if q < i then a q else if q = i then c q else b q) =
        (∏ q ∈ Finset.univ.filter (fun q => q < i), a q) * c i *
          ∏ q ∈ Finset.univ.filter (fun q => i < q), b q := by
    rw [Finset.prod_filter, Finset.prod_filter]
    have hc : c i = ∏ q : Fin γ.k, if q = i then c q else 1 := by simp
    rw [hc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    by_cases hqi : q < i
    · have hiq : ¬ i < q := not_lt_of_ge hqi.le
      simp [hqi, hiq, ne_of_lt hqi]
    by_cases hiq : i < q
    · simp [hqi, hiq, ne_of_gt hiq]
    have hq : q = i := by omega
    simp [hq]
  unfold gaussianBase
  simp only [A, ite_apply]
  symm
  apply hfactor
end Auto.aux_inductPositiveTerms
