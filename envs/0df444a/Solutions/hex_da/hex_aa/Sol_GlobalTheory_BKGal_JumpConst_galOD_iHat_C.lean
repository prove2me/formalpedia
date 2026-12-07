-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpConst.galOD_iHat_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:35:23.415074+00:00
-- url     : https://prove2.me/submissions/ebfd4209-50f6-45ff-9374-9146166a4cd2

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_16.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionConstantsGaloisComm
import Theorems.hex_06.hex_a2.Thm_GlobalTheory_BKGal_JumpConst_galOD_iHat_piHat
import Theorems.hex_ff.hex_5a.Thm_GlobalTheory_BKGal_JumpConst_galOD_iHat_algebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpConst
variable {l : ℕ} [hl : Fact l.Prime]
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O]
variable {O}
variable {O : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {e : ℕ} [NeZero e] (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  [NormedAlgebra ℚ_[l] K] [CompleteSpace K] (ϖ : PiSys l e)
namespace GlobalTheory.BKGal.JumpConst
theorem _root_.solution {g : GQ l} (hg : g (ϖ.seq 0) = ϖ.seq 0)
    (c : AdjoinRoot (Polynomial.X ^ e + Polynomial.C (l : K))) :
    galOD O g (ϖ.iHat O K (AhatEq.equivAhat O K l e (PowerSeries.C c))) =
      ϖ.iHat O K (AhatEq.equivAhat O K l e (PowerSeries.C c)) := by
  let F : Subring (Ahat O K l e) :=
    RingHom.eqLocus ((galOD O g).toRingHom.comp (ϖ.iHat O K).toRingHom) (ϖ.iHat O K).toRingHom
  change AhatEq.equivAhat O K l e (PowerSeries.C c) ∈ F
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective c
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add]; exact F.add_mem hp hq
  | monomial n k =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, map_pow,
      map_mul, map_pow]
    refine F.mul_mem ?_ (F.pow_mem (galOD_iHat_piHat K ϖ hg) n)
    have : PowerSeries.C (AdjoinRoot.of (Polynomial.X ^ e + Polynomial.C (l : K)) k) =
        algebraMap K (AdjoinRoot (Polynomial.X ^ e + Polynomial.C (l : K)))⟦X⟧ k := by
      rw [PowerSeries.algebraMap_apply]; rfl
    rw [this, AlgEquiv.commutes]
    exact galOD_iHat_algebraMap K ϖ g k
end GlobalTheory.BKGal.JumpConst
