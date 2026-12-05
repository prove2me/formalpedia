-- Prove2me | solution 1 for GlobalTheory.RowTieRead.levels
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:21:34.927921+00:00
-- url     : https://prove2.me/submissions/1f18373e-b2a5-48f2-aa11-8cf9b49bef87

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_6f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakCompatibilityOfRealRowSideAdelicChain
import Theorems.hex_e6.hex_8d.Thm_GlobalTheory_HilbertLevels_measY
import Theorems.hex_53.hex_38.Thm_GlobalTheory_HilbertLevels_nP_pos
import Theorems.hex_f4.hex_a0.Thm_GlobalTheory_HilbertLevels_scaled
import Theorems.hex_7d.hex_86.Thm_GlobalTheory_RowTieRead_eW_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.RecTie
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.RowTieRead
open GlobalTheory.HilbertLevels
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R)
variable (I : RowIds (RowSide.sharp D) (toChainReal R F tupT hm hTop) true)
variable {n : ℕ} {bs : OrthonormalBasis (Fin n) ℂ D.what₂.EE} {ty : Fin n → D.what₂.FT}
theorem solution (hM : R.IsModels) (hRS : RowSideReal (RowSide.sharp D) (toChainReal R F tupT hm hTop) true I bs ty)
    (μ : D.what₂.Tup) (hμ : Used0 D μ) (j : ℕ) (hj : j < D.R.m) :
    IsQuot (Yc D j) (nuW R F (tupT μ) j) (fdW R (tupT μ) j) ∧ 0 < cW F j ∧ ∀ x y : D.what₂.Mult μ j,
      ⟪x, y⟫_ℂ = (cW F j : ℂ) * ipT (R.MY j) (nuW R F (tupT μ) j) (fdW R (tupT μ) j)
        (eW R F tupT hm hTop I μ hμ j y).1 (eW R F tupT hm hTop I μ hμ j x).1 := by
  cases j with
  | zero =>
    refine ⟨scaled (inv_pos.2 (nP_pos F true)) hM.ν0.1.1 hM.ν0.2, one_pos, fun x y => ?_⟩
    rw [← LinearIsometryEquiv.inner_map_map (D.what₂.multZero μ)]
    refine (hRS.ee _ _).trans ?_
    show _ = ((1 : ℝ) : ℂ) * _
    rw [Complex.ofReal_one, one_mul]
    rfl
  | succ j =>
    have h2 : j + 1 ≤ D.R.m - 1 := by omega
    refine ⟨measY R hM (tupT μ) h2 hm, inv_pos.2 (nP_pos F true), fun x y => ?_⟩
    refine (hRS.mult μ hμ (j + 1) (by omega) h2 x y).trans ?_
    rw [eW_pos R F tupT hm hTop I μ hμ (j + 1) (by omega) h2 x, eW_pos R F tupT hm hTop I μ hμ (j + 1) (by omega) h2 y]
    rfl
