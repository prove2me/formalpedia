-- Prove2me | solution 1 for Formalism.MainNotions.J.idxColTie_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:20:38.513631+00:00
-- url     : https://prove2.me/submissions/e7fc1060-ccf2-4fd0-a14c-7d2cb0588d1b

import Mathlib
import Definitions.hex_fc.hex_86.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLp
import Definitions.hex_b7.hex_4d.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLe
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Theorems.hex_8d.hex_00.Thm_Formalism_MainNotions_J_idxColLoc_eq
import Theorems.hex_be.hex_ea.Thm_Formalism_MainNotions_J_finprod_typed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Finset NumberField IsDedekindDomain Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (h : ∀ i, StandardLattice.SplitsF D (D.host.g i)) : IdxColTie D := by
  have : ∀ i, Fact (D.host.g i).Prime := fun i => ⟨D.host.g_prime i⟩
  unfold IdxColTie StandardLattice.idxPi S.gaG
  rw [finprod_typed D h (fun N => ∏ i ∈ Finset.Icc 1 D.R.k, ((N : ℝ) ^ i - 1)), idxColLoc_eq, idxColLoc_eq]
end Formalism.MainNotions.J
