-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.increaseBase_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:30:12.784022+00:00
-- url     : https://prove2.me/submissions/9c0a7ce8-b133-4e9f-93d8-b9aa2baf87ec

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_a7.hex_26.Thm_Auto_aux_gammaGaussian_memW0
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
public import Theorems.hex_2e.hex_55.Thm_Auto_fintype_plane_product_memW0
public import Theorems.hex_95.hex_4b.Thm_Auto_nKernelWellDefinedness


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
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (i : Fin γ.k) (ι : MultiplierIndex γ) (j : ℤ) :
    MemW0 (increaseBase γ hkn i ι j) := by
  let A : Fin γ.k → RealPlane → ℝ := fun q =>
    if q < i then gammaGaussian γ q j else if i < q then
      gammaGaussian γ q (j - 1) else fun v => |nMultiplier γ hkn ι i j v|
  have hA (q : Fin γ.k) : MemW0 (A q) := by
    by_cases hlt : q < i
    · simpa [A, hlt] using aux_gammaGaussian_memW0 γ q j
    by_cases hgt : i < q
    · simpa [A, hlt, hgt] using aux_gammaGaussian_memW0 γ q (j - 1)
    · have hqi : q = i := by omega
      subst q
      simpa [A, hlt, hgt] using
        aux_memW0_abs (nKernelWellDefinedness γ hkn ι i j)
  have hprod : MemW0 (fun x : RealVector γ.k × RealVector γ.k =>
      ∏ q, A q (x.1 q, x.2 q)) :=
    fintype_plane_product_memW0 γ.k A hA
  convert hprod using 1
  funext x
  have hfactor (a b c : Fin γ.k → ℝ) :
      (∏ q, if q < i then a q else if i < q then b q else c q) =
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
  unfold increaseBase
  simp only [A, ite_apply]
  symm
  apply hfactor
end Auto.aux_inductPositiveTerms
