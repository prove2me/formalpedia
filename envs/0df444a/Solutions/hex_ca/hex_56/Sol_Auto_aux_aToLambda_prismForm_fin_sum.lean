-- Prove2me | solution 1 for Auto.aux_aToLambda_prismForm_fin_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:56.459759+00:00
-- url     : https://prove2.me/submissions/0bcdc015-9f8f-40e6-936c-b645ba52b886

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_2c.hex_6a.Thm_Auto_aux_aToLambda_oneTensorSquare_memW0
public import Theorems.hex_7a.hex_62.Thm_Auto_aux_mToK_finset_sum
public import Theorems.hex_4d.hex_65.Thm_Auto_aux_prismBrascampLiebForm_finset_sum
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open aux_aToLambda
namespace Auto
theorem _root_.solution {d J : ℕ}
    (phi : Fin J → SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    prismForm (d + 1) 1 (by omega) (by omega)
      (fun y ↦ ∑ j, phi j (y.1 0) * phi j (y.2 0))
      (fun i x ↦ transformedFunctions f i x) =
      ∑ j, prismForm (d + 1) 1 (by omega) (by omega)
        (fun y ↦ phi j (y.1 0) * phi j (y.2 0))
        (fun i x ↦ transformedFunctions f i x) := by
  have hM (j : Fin J) : MemW0 (fun y : RealVector 1 × RealVector 1 =>
      phi j (y.1 0) * phi j (y.2 0)) :=
    oneTensorSquare_memW0 (phi j)
  have hK (j : Fin J) : MemW0 (mToK 1 (by omega)
      (fun y : RealVector 1 × RealVector 1 => phi j (y.1 0) * phi j (y.2 0))) :=
    mToK_memW0 (d + 1) 1 (by omega) (by omega) _ (hM j)
  unfold prismForm
  rw [aux_mToK_finset_sum 1 J (by omega)
    (fun j y => phi j (y.1 0) * phi j (y.2 0)) hM]
  rw [aux_prismBrascampLiebForm_finset_sum (d + 1) 1 J (by omega) (by omega)
    (fun j => mToK 1 (by omega)
      (fun y => phi j (y.1 0) * phi j (y.2 0))) hK]
end Auto
