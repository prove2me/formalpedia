-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramP.prime_of_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:32.176323+00:00
-- url     : https://prove2.me/submissions/aab83294-a146-4104-a2d9-9c16fc982722

import Mathlib
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.L2.SG.Pf.LocUnramP
theorem _root_.solution (ϖ : 𝒪[(D.s.atP p).Fp]) (h : Irreducible ϖ) : Prime ϖ := by
  haveI := (D.s.atP p).lf
  first
  | exact h.prime
  | exact UniqueFactorizationMonoid.irreducible_iff_prime.1 h
  | exact PrincipalIdealRing.irreducible_iff_prime.1 h
end Formalism.L2.SG.Pf.LocUnramP
