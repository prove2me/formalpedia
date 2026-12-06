-- Prove2me | solution 1 for GlobalTheory.HalfUnit.int_of_unit_tops
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:50:14.73287+00:00
-- url     : https://prove2.me/submissions/8c4de7be-b7a0-42de-a2fc-5ca9e9120243

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_46.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralInverseAtSplitPlacesOfUnitsStatement
import Definitions.hex_6e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIdempotentMulOfUnitTopBlockReductions
import Theorems.hex_1f.hex_b6.Thm_GlobalTheory_HalfUnit_adj_eq
import Theorems.hex_80.hex_57.Thm_GlobalTheory_HalfUnit_isIntM_adjugate
import Theorems.hex_e1.hex_a3.Thm_GlobalTheory_HalfUnit_isIntM_mul
import Theorems.hex_34.hex_f4.Thm_GlobalTheory_HalfUnit_isIntM_smul
import Theorems.hex_fb.hex_24.Thm_GlobalTheory_HalfUnit_isUnit_res_det
import Theorems.hex_6f.hex_90.Thm_GlobalTheory_HalfUnit_mul_smul_fix
import Theorems.hex_bd.hex_6a.Thm_GlobalTheory_HalfUnit_redM_mul
import Theorems.hex_bf.hex_82.Thm_GlobalTheory_HalfUnit_smul_mul_fix
import Theorems.hex_1a.hex_00.Thm_GlobalTheory_HalfUnit_topL_isIntM
import Theorems.hex_91.hex_56.Thm_GlobalTheory_HalfUnit_topL_mul
import Theorems.hex_21.hex_91.Thm_GlobalTheory_HalfUnit_topL_neg
import Theorems.hex_19.hex_37.Thm_GlobalTheory_HalfUnit_topL_pos
import Theorems.hex_12.hex_84.Thm_GlobalTheory_HalfUnit_topL_redM
import Theorems.hex_7a.hex_e3.Thm_GlobalTheory_T_exists_integral_inverse_at_splitPlaces_of_units
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HalfUnit
variable {D : D7}
local notation "SI" => Formalism.L2.Herm.intAf D.host.F D.host.E
end GlobalTheory.HalfUnit
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HalfUnit
variable {D : D7}
local notation "SI" => Formalism.L2.Herm.intAf D.host.F D.host.E
end GlobalTheory.HalfUnit
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HalfUnit
theorem solution : ∀ {D : D7} (m n : ℕ), n ≤ m → ∀ (Z : Finset (Pl D.host.E)) (e : AE D), IsIdemSum e Z → ∀ (u : Matrix (Fin m) (Fin n) (EAf D)) (γ : GL (Fin n) (EAf D)), IsIntM u → IsIntM (HMul.hMul u (γ⁻¹ : GL (Fin n) (EAf D)).1) → (∀ i j, toEAf D e * u i j = u i j) → (∀ PP ∈ Z, IsUnit (topL n (redM PP u)).det) → (∀ PP ∈ Z, IsUnit (topL n (redM PP (HMul.hMul u (γ⁻¹ : GL (Fin n) (EAf D)).1))).det) → IsIntM (toEAf D e • γ.1) ∧ IsIntM (toEAf D e • (γ⁻¹ : GL (Fin n) (EAf D)).1) ∧ ∀ PP ∈ Z, topL n (redM PP (HMul.hMul u (γ⁻¹ : GL (Fin n) (EAf D)).1)) * redM PP (toEAf D e • γ.1) = topL n (redM PP u) := by
  intro D m n hnm Z e he u γ hu hv hfu hU hV
  have hUi : IsIntM (topL n u) := topL_isIntM hu
  have hVi : IsIntM (topL n (u * (γ⁻¹ : GL (Fin n) (EAf D)).1)) := topL_isIntM hv
  have hVeq : topL n (u * (γ⁻¹ : GL (Fin n) (EAf D)).1) = topL n u * (γ⁻¹ : GL (Fin n) (EAf D)).1 :=
    topL_mul hnm _ _
  have hUeq : topL n u = topL n (u * (γ⁻¹ : GL (Fin n) (EAf D)).1) * γ.1 := by
    rw [hVeq, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hfU : toEAf D e • topL n u = topL n u := by
    ext i j
    by_cases h : i.val < m ∧ j.val < n
    · rw [Matrix.smul_apply, topL_pos _ h, smul_eq_mul, hfu]
    · rw [Matrix.smul_apply, topL_neg _ h, smul_zero]
  have hfV : toEAf D e • topL n (u * (γ⁻¹ : GL (Fin n) (EAf D)).1) = topL n (u * (γ⁻¹ : GL (Fin n) (EAf D)).1) := by
    rw [hVeq]
    exact smul_mul_fix _ _ _ hfU
  obtain ⟨w, hw, hwe⟩ := GlobalTheory.T.exists_integral_inverse_at_splitPlaces_of_units Z e he _ (det_mem hUi) fun PP hPP =>
    isUnit_res_det PP hUi (by rw [← topL_redM]; exact hU PP hPP)
  obtain ⟨w', hw', hwe'⟩ := GlobalTheory.T.exists_integral_inverse_at_splitPlaces_of_units Z e he _ (det_mem hVi) fun PP hPP =>
    isUnit_res_det PP hVi (by rw [← topL_redM]; exact hV PP hPP)
  have hγ := adj_eq _ _ _ (toEAf D e) w' hUeq hwe' hfU
  have hγi := adj_eq _ _ _ (toEAf D e) w hVeq hwe hfV
  have hfγ : IsIntM (toEAf D e • γ.1) := by
    rw [hγ]
    exact isIntM_mul (isIntM_smul hw' (isIntM_adjugate hVi)) hUi
  refine ⟨hfγ, ?_, ?_⟩
  · rw [hγi]
    exact isIntM_mul (isIntM_smul hw (isIntM_adjugate hUi)) hVi
  · intro PP _
    rw [topL_redM, topL_redM, ← redM_mul PP hVi hfγ, mul_smul_fix _ _ _ _ hUeq hfU]
