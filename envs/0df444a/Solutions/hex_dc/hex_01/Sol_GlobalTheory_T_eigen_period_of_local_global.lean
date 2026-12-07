-- Prove2me | solution 1 for GlobalTheory.T.eigen_period_of_local_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:09.685902+00:00
-- url     : https://prove2.me/submissions/88274e5d-dea8-40cf-a637-e21c08fdcca8

import Mathlib
import Definitions.hex_53.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenPeriodOfLocalGlobal
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_9e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenPeriodOfLocalGlobalStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_63.hex_8e.Thm_GlobalTheory_TameEig_eigPd_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, SumRepresentations.AdmA D → LGC D → RbEx D → EigPd D := by
  first | exact @GlobalTheory.TameEig.eigPd_holds | exact GlobalTheory.TameEig.eigPd_holds | (intros; apply GlobalTheory.TameEig.eigPd_holds <;> assumption)
end _root_.GlobalTheory.T
