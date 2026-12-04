-- Prove2me | solution 1 for Formalism.L2.Ker.KS.good_add
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T20:09:42.877003+00:00
-- url     : https://prove2.me/submissions/34a6b95c-5e57-4efd-b74e-dec99a15008b

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_67.hex_a4.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexNeZeroOfNsmulMem
import Definitions.hex_b7.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NormLeOneOfRoot
import Definitions.hex_83.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NsmulRelIdxMem
import Definitions.hex_f8.hex_f8.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapDet
import Theorems.hex_92.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_good_add
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions
open Formalism.L2.Th1.H (stdLat pow4 imgLat relIdx IsIsom IsSelfDual dualLat altE)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
theorem solution {p : ℕ} (hp : p.Prime) (Lt : AddSubgroup V) (T : V →ₗ[ℂ] V) {x y : V} (hx : Good p Lt T x) (hy : Good p Lt T y) :
    Good p Lt T (x + y) := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := hy
  refine ⟨a * b, fun h => (hp.dvd_mul.1 h).elim ha hb, ?_⟩
  have e : ((a * b : ℕ) : ℂ) • T (x + y) = b • ((a : ℂ) • T x) + a • ((b : ℂ) • T y) := by
    rw [map_add, smul_add, ← Nat.cast_smul_eq_nsmul ℂ b, ← Nat.cast_smul_eq_nsmul ℂ a, smul_smul,
      smul_smul, Nat.cast_mul, mul_comm (b : ℂ)]
  rw [e]
  exact Lt.add_mem (Lt.nsmul_mem hax b) (Lt.nsmul_mem hby a)
