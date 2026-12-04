-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocCP.psiE_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:21:33.682316+00:00
-- url     : https://prove2.me/submissions/0f228b13-e77f-4428-ac89-32e15a556476

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_b3.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreMore
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous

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
theorem _root_.solution (z : (D.s.atP p).Ep) (hz : ‖trQ p z‖ ≤ 1) : (D.s.atP p).psiE z = 1 := by
  obtain ⟨a, ⟨n, hden⟩, hle, heq⟩ := (D.s.atP p).psiE_def z
  change ‖trQ p z - (a : ℚ_[Loc.resChar p])‖ ≤ 1 at hle
  have ha : ‖(a : ℚ_[Loc.resChar p])‖ ≤ 1 := by
    have h := Padic.nonarchimedean (trQ p z) (-(trQ p z - (a : ℚ_[Loc.resChar p])))
    rw [norm_neg, ← sub_eq_add_neg, sub_sub_cancel] at h
    exact h.trans (max_le hz hle)
  have h1 := den_one_of (Loc.resChar p) a n hden ha
  have ha' : ((a.num : ℚ) : ℂ) = (a : ℂ) := by rw [Rat.coe_int_num_of_den_eq_one h1]
  rw [heq, ← ha', Rat.cast_intCast, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I a.num
end Formalism.L2.SG.Pf.LocCP
