-- Prove2me | solution 1 for Auto.aux_singlyCancellativeAProduct_normalize
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:44:38.013989+00:00
-- url     : https://prove2.me/submissions/4ad0e4fc-d585-4cfa-8073-ff49172ecf8c

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_e3.hex_85.Thm_Auto_aux_finCast_succ

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ) (hk : 1 ≤ k)
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ)
    (y : RealVector k × RealVector k) (r : ℝ) (x : RealVector (d + 1)) :
    aux_singlyCancellativeAProduct (k + 1 + d) k hk (by omega) F y r
      (aux_oldPrismTail k d x) =
      ∏ h : Fin k → Fin 2, ∏ i : Fin (d + 1),
        F (prismIndex hk (by omega) (Fin.cast (by omega) i.succ))
          (prismPoint (n := k + 1 + d) (k := k) hk (by omega) y
            (Fin.cons r (aux_oldPrismTail k d x)) h
            (Fin.cast (by omega) i.succ)) := by
  unfold aux_singlyCancellativeAProduct
  apply Finset.prod_congr rfl
  intro h _
  let e : Fin (d + 1) ≃ Fin (k + 1 + d - k) := finCongr (by omega)
  let g : Fin (k + 1 + d - k) → ℝ := fun i =>
    F (prismIndex hk (by omega) i.succ)
      (prismPoint (n := k + 1 + d) (k := k) hk (by omega) y
        (Fin.cons r (aux_oldPrismTail k d x)) h i.succ)
  rw [← e.prod_comp g]
  apply Finset.prod_congr rfl
  intro i _
  dsimp [g, e]
  have hsucc :
      (Fin.cast (by omega : d + 1 = k + 1 + d - k) i).succ =
        Fin.cast (by omega : d + 1 + 1 = k + 1 + d - k + 1) i.succ := by
    symm
    exact aux_finCast_succ (by omega) i
  simp [finCongr]
end Auto
