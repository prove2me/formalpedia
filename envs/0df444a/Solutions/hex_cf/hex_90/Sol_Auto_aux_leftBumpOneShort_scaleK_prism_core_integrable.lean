-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_scaleK_prism_core_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:35:34.580582+00:00
-- url     : https://prove2.me/submissions/fd222a40-5189-4445-a3b0-9e5512fa9490

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_3e.hex_8b.Thm_Auto_aux_leftBumpOneShort_scaleK_triple_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (d : ℕ) (s : ℝ) (hs : 0 < s) (psi : SchwartzMap ℝ ℝ)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ) :
    Integrable (fun q : ℝ × ((RealVector 1 × ℝ) × RealVector (d + 1)) =>
      aux_leftBumpOneShort_scaleK s psi q.1 q.2.1 *
        F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) (0 : Fin (d + 1)))
          q.2.2)
      ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) := by
  have hK := aux_leftBumpOneShort_scaleK_triple_integrable s hs psi
  have hF : Integrable
      (F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega)
        (0 : Fin (d + 1))) : RealVector (d + 1) → ℝ) :=
    (F _).integrable
  let assoc : ((ℝ × (RealVector 1 × ℝ)) × RealVector (d + 1)) ≃ᵐ
      ℝ × ((RealVector 1 × ℝ) × RealVector (d + 1)) :=
    MeasurableEquiv.prodAssoc
  have hassoc : MeasurePreserving assoc
      (((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume).prod volume)
      ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod (volume.prod volume)) := by
    dsimp [assoc]
    exact MeasureTheory.measurePreserving_prodAssoc _ _ _
  have hprod := hK.mul_prod hF
  have hcomp := (hassoc.symm assoc).integrable_comp_of_integrable hprod
  rw [Measure.volume_eq_prod (RealVector 1 × ℝ) (RealVector (d + 1))]
  convert hcomp using 1
  rfl
end Auto
