-- Prove2me | solution 1 for Formalism.MainNotions.GL3Theta.relDetP_of_relDetPinned
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:41:09.098611+00:00
-- url     : https://prove2.me/submissions/a155d128-0a47-4361-a984-53d639128e0c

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
theorem _root_.solution (D : D7) (idl : D.Dt ⧸ D.UO → IdE D) (h : RelDetPinned D idl) (hd : detIdP D) :
    relDetP D := by
  obtain ⟨hinj, -, hm, hz, hdet⟩ := h
  intro p _ lam N L L₀ hL
  obtain ⟨n, z, hn, hp, hnz⟩ := hd p lam N L L₀ hL
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨m + 1, z, hn, hp, hinj ?_⟩
  rw [idl_pow hm, hdet, hnz, hz]
end Formalism.MainNotions.GL3Theta
