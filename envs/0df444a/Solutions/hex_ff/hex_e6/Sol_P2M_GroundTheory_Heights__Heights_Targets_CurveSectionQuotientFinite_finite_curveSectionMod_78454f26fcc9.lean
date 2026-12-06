-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_finite_curveSectionMod_78454f26fcc9
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:25:13.225072+00:00
-- url     : https://prove2.me/submissions/3f9bba30-a341-4337-ba4e-040fb740cc45

import Mathlib
import Definitions.hex_6e.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertIndexSteps
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e9.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCurveCharts
import Definitions.hex_89.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFnFieldTrdeg
import Definitions.hex_fb.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveSectionQuotFinite
import Theorems.hex_c6.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Closed_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_KH_Cond_06db5f50b039
import Theorems.hex_3b.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_proof_aee69f51dac1
import Theorems.hex_a7.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_Targets_exists_chart_69e894168a06
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.CoordinateConeArithVar
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveSectionQuotientFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
theorem solution (y : (Σ k, ι k) → Ω) (hP : IsArithVar (mCoordIdeal y) 1) (a : K → ℤ) :
    Module.Finite ℤ (curveSectionMod y a) := by
  obtain ⟨c, -, hc⟩ := exists_chart hP
  have hfg : (chartLat y a 1).FG :=
    HilbertSamuel.SectionLatticeFinite.proof HilbertSamuel.Closed.ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cond K ι Ω y a 1
      (fun k => ⟨c k, hc k⟩)
  have : Module.Finite ℤ (chartLat y a 1) :=
    Module.Finite.iff_addGroup_fg.mpr ((AddGroup.fg_iff_addSubgroup_fg _).mpr hfg)
  let f : curveSectionMod y a →+ chartLat y a 1 :=
    { toFun := fun m => ⟨m, m.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact Module.Finite.of_injective f.toIntLinearMap fun u v h =>
    Subtype.ext (congrArg (fun z : chartLat y a 1 => (z : Ω)) h)
