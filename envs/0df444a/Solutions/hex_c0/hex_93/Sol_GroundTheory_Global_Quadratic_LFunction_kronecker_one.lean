-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.LFunction_kronecker_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:38:24.110319+00:00
-- url     : https://prove2.me/submissions/355878b1-8a47-4bb2-abc6-86d0d9e6b1aa

import Mathlib
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Theorems.hex_2f.hex_ef.Thm_GroundTheory_Global_Quadratic_kronecker_ne_one
import Theorems.hex_49.hex_fb.Thm_GroundTheory_Global_Quadratic_continuedDedekindZeta_eq_mul
import Theorems.hex_5b.hex_f2.Thm_GroundTheory_Global_tendsto_sub_one_mul_continuedDedekindZeta
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology Complex NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution :
    DirichletCharacter.LFunction (kronecker K) 1 = (dedekindZeta_residue K : ℂ) := by
  refine tendsto_nhds_unique ?_ (tendsto_sub_one_mul_continuedDedekindZeta K)
  have hc := (DirichletCharacter.differentiable_LFunction (kronecker_ne_one K)).continuous.continuousAt
    (x := 1)
  have h := riemannZeta_residue_one.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rw [one_mul] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  show _ = (s - 1) * continuedDedekindZeta K s
  rw [continuedDedekindZeta_eq_mul K hs, mul_assoc]
end GroundTheory.Global.Quadratic
