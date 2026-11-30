-- Prove2me | solution 1 for Formalism.MainNotions.GL3Theta.powRatAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:18:58.504712+00:00
-- url     : https://prove2.me/submissions/62cef282-8a7a-4cc4-b598-fdee4d1ffe6a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Theorems.hex_13.hex_80.Thm_Formalism_MainNotions_GL3Theta_idl_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Theta
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.GL3Theta
theorem _root_.solution (D : D7) (idl : D.Dt ⧸ D.UO → IdE D) (h : RelDetPinned D idl) (hn : NormOnePowerPrincipal D) :
    PowRatAll D := by
  obtain ⟨hinj, hN1, hm, hz, -⟩ := h
  intro t
  obtain ⟨n, z, hn, hnz⟩ := hn (idl (QuotientGroup.mk t)) ((hN1 _).2 ⟨_, rfl⟩)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hq : (QuotientGroup.mk (D.e1Dt z) : D.Dt ⧸ D.UO) = QuotientGroup.mk (t ^ (m + 1)) := by
    apply hinj
    rw [hz, ← hnz, QuotientGroup.mk_pow, idl_pow hm]
  refine ⟨m + 1, z, ?_⟩
  unfold PowRat
  exact ⟨hn, (D.e1Dt z)⁻¹ * t ^ (m + 1), QuotientGroup.eq.mp hq, (mul_inv_cancel_left _ _).symm⟩
end Formalism.MainNotions.GL3Theta
