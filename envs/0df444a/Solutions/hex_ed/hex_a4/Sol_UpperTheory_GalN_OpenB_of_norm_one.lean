-- Prove2me | solution 1 for UpperTheory.GalN.OpenB.of_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:43:22.491598+00:00
-- url     : https://prove2.me/submissions/15e30d5f-abc0-4d00-82d4-bcc719307632

import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_9d.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AllCuspidalOpenBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace UpperTheory.GalN
namespace OpenB
theorem _root_.solution {q : ℕ} (hq : 1 < q) {α : ℂ} (h : ‖α‖ = 1) : OpenB q α := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [OpenB, h]
  exact ⟨Real.rpow_lt_one_of_one_lt_of_neg hq' (by norm_num), Real.one_lt_rpow hq' (by norm_num)⟩
end OpenB
end UpperTheory.GalN
