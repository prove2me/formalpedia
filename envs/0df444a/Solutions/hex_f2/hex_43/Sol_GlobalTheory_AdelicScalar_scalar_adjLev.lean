-- Prove2me | solution 1 for GlobalTheory.AdelicScalar.scalar_adjLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:18:34.099843+00:00
-- url     : https://prove2.me/submissions/578e363f-b133-457e-84e1-a57cc3fa11f1

import Mathlib
import Definitions.hex_54.hex_ba.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_MassNumeric
import Definitions.hex_48.hex_f6.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_HostTorsionOrderLe
import Definitions.hex_d8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOfClassSums
import Definitions.hex_72.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearLift
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2a.hex_19.Thm_GlobalTheory_AdelicScalar_scalar_of_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
open GlobalTheory GlobalTheory.AdelicScalar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.AdelicScalar
theorem _root_.solution {Pg : Finset (Pl D.host.E)} {r : ℕ} (P : LevelP Pg r ℂ) {X Y : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    (th : X →ₗ[ℂ] Y) (U : Submodule ℂ Y) (hU : U ≠ ⊥) (a : ℝ) (E : ℂ) (ha : 0 < a * ‖E‖)
    (h : ∀ y ∈ U, ∀ y', inner ℂ (LinearMap.adjoint th y) (LinearMap.adjoint th y') =
      (((((Nat.card P.H : ℕ) : ℝ) * a : ℝ) : ℂ) * E) * inner ℂ y y') :
    ∀ y ∈ U, th (adjLev P th y) = ((a * ‖E‖ : ℝ) : ℂ) • y := by
  intro y hy
  have hP : 0 < Nat.card P.H := Nat.card_pos
  have ha0 : 0 ≤ a := by
    by_contra hneg
    exact absurd ha (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hneg).le (norm_nonneg E)))
  rw [adjLev, LinearMap.smul_apply, map_smul, scalar_of_form th U hU _ h y hy, smul_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  congr 1
  have : ((Nat.card P.H : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  push_cast
  field_simp
end GlobalTheory.AdelicScalar
