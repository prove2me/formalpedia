-- Prove2me | solution 1 for Formalism.L2.Ker.IntOff.expE
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T18:47:39.484075+00:00
-- url     : https://prove2.me/submissions/b55d8a19-5011-42bd-b147-83db73626985

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Theorems.hex_ff.hex_ac.Thm_Formalism_L2_Ker_IntOff_exp_rat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Finset ℕ}
theorem solution {H : Sesq V} {c : ℝ} {Λ : AddSubgroup V} (hL : LatInt H c Λ) {x y : V} (hx : TorS Λ S x) (hy : TorS Λ S y) (k : ℤ) :
    IntOff S (Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I * (altE H x y : ℂ)))) := by
  have h_altE_nsmul : (H : Sesq V) → (a b : ℕ) → (x y : V) → altE H (a • x) (b • y) = (a : ℝ) * (b : ℝ) * altE H x y :=
    fun H a b x y => by
      simp only [altE, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      ring
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := hy
  obtain ⟨m, hm⟩ := hL.2.1 _ hax _ hby
  refine IntOff.exp_rat (n := a * b) (Nat.mul_pos ha.1 hb.1) (m := m) ?_ k
  rw [← hm, h_altE_nsmul]; push_cast; ring
