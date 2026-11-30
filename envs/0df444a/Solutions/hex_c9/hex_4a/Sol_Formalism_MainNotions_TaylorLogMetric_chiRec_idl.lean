-- Prove2me | solution 1 for Formalism.MainNotions.TaylorLogMetric.chiRec_idl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:12:47.129144+00:00
-- url     : https://prove2.me/submissions/cbdafbd1-6da0-4090-a723-02bba2e5fb19

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
open NumberField Formalism.BasicNotions Classical
open scoped Pointwise
namespace Formalism.MainNotions.TaylorLogMetric
theorem _root_.solution (D : D7) (idl : D.Dt ⧸ D.UO → IdE D) (h : Function.Injective idl) (x : D.Dt ⧸ D.UO) :
    chiRec D idl (idl x) = ((chiQ D x : ℂˣ) : ℂ) := by
  have hx : ∃ y, idl y = idl x := ⟨x, rfl⟩
  unfold chiRec
  rw [dif_pos hx, h hx.choose_spec]
end Formalism.MainNotions.TaylorLogMetric
