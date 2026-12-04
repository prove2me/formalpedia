-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocCP.trQ_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:33:40.053415+00:00
-- url     : https://prove2.me/submissions/430d7f21-8da5-4fca-be7b-27104554afca

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_b3.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreMore
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Theorems.hex_76.hex_3c.Thm_Formalism_L2_SG_Pf_LocCP_t2Fp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocCP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel MeasureTheory Topology
attribute [local instance] factRes
variable {D : D7} (p : PlF D)
namespace Formalism.L2.SG.Pf.LocCP
theorem _root_.solution : Continuous (trQ p) := by
  haveI := (D.s.atP p).lf
  haveI := t2Fp p
  haveI := (D.s.atP p).top
  haveI := (D.s.atP p).free
  haveI := (D.s.atP p).qlFin
  haveI := IsModuleTopology.toContinuousAdd (D.s.atP p).Fp (D.s.atP p).Ep
  letI := ((algebraMap (D.s.atP p).Fp (D.s.atP p).Ep).comp
    (algebraMap ℚ_[Loc.resChar p] (D.s.atP p).Fp)).toAlgebra
  haveI : IsScalarTower ℚ_[Loc.resChar p] (D.s.atP p).Fp (D.s.atP p).Ep :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : ContinuousSMul ℚ_[Loc.resChar p] (D.s.atP p).Fp := by
    refine ⟨?_⟩
    have : (fun x : ℚ_[Loc.resChar p] × (D.s.atP p).Fp => x.1 • x.2) =
        fun x => algebraMap ℚ_[Loc.resChar p] (D.s.atP p).Fp x.1 * x.2 := by
      funext x; exact Algebra.smul_def _ _
    rw [this]
    exact ((D.s.atP p).qlCont.comp continuous_fst).mul continuous_snd
  have e : trQ p = fun y => Algebra.trace ℚ_[Loc.resChar p] (D.s.atP p).Fp
      (Algebra.trace (D.s.atP p).Fp (D.s.atP p).Ep y) := by
    funext y; unfold trQ; exact (Algebra.trace_trace (S := (D.s.atP p).Fp) y).symm
  rw [e]
  have h1 : Continuous (Algebra.trace (D.s.atP p).Fp (D.s.atP p).Ep) :=
    IsModuleTopology.continuous_of_linearMap _
  have h2 : Continuous (Algebra.trace ℚ_[Loc.resChar p] (D.s.atP p).Fp) :=
    LinearMap.continuous_of_finiteDimensional _
  exact h2.comp h1
end Formalism.L2.SG.Pf.LocCP
