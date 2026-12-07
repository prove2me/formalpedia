-- Prove2me | solution 2 for GlobalTheory.RawLift.Model.cA_inc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:20:42.477484+00:00
-- url     : https://prove2.me/submissions/7df9ed3d-c6ad-4a6f-a4de-23cf51709917

import Mathlib
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_dc.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntegrandPeriodic
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_BesselCompare_cA_inc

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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.Model
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D} {χV χW : (AE D)ˣ →* Circle}
  {om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
theorem solution (e : D.host.E) : cA D (incA D e) = incA D (star e) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | (ext; simp) | simp | simp_all | ring | omega | tauto
