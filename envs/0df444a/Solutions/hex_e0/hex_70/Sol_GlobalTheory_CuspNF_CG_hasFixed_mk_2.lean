-- Prove2me | solution 2 for GlobalTheory.CuspNF.CG.hasFixed_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:10:07.926278+00:00
-- url     : https://prove2.me/submissions/35822cde-62eb-40cc-ab14-b51d46893297

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DifferentiableAtChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.LFun GlobalTheory.CuspRep
open scoped ContDiff Classical
open GlobalTheory GlobalTheory.CuspNF
variable (E : Type) [Field E] [NumberField E]
variable {E} {a : ℕ}
open GlobalTheory.CuspNF.CG
theorem solution (π : CuspSub E a) (U : Subgroup (GL (Fin a) (Af E))) :
    (mk π).HasFixed U ↔ π.HasFixed U := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
