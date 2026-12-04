-- Prove2me | solution 2 for Formalism.L2.Ker.IntOff.expE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:22:49.53817+00:00
-- url     : https://prove2.me/submissions/e5911074-f9e4-4adf-83d2-e155bc20c889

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
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_Ker_altE_nsmul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
namespace Formalism.L2.Ker
namespace IntOff
theorem _root_.solution {H : Sesq V} {c : ℝ} {Λ : AddSubgroup V} (hL : LatInt H c Λ) {x y : V} (hx : TorS Λ S x) (hy : TorS Λ S y) (k : ℤ) :
    IntOff S (Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I * (altE H x y : ℂ)))) := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := hy
  obtain ⟨m, hm⟩ := hL.2.1 _ hax _ hby
  refine IntOff.exp_rat (n := a * b) (Nat.mul_pos ha.1 hb.1) (m := m) ?_ k
  rw [← hm, altE_nsmul]; push_cast; ring
end IntOff
end Formalism.L2.Ker
