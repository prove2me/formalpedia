-- Prove2me | solution 1 for Formalism.MainNotions.J.column_row_ranks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:42:36.195323+00:00
-- url     : https://prove2.me/submissions/5500034d-a095-4f46-b66f-0fb512ed922b

import Mathlib
import Definitions.hex_7d.hex_13.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLb
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_b7.hex_4d.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLe
import Theorems.hex_bd.hex_a8.Thm_Formalism_MainNotions_J_signature_at_zero_sum
import Theorems.hex_12.hex_f6.Thm_Formalism_MainNotions_J_two_le_signature_at_zero
import Theorems.hex_1e.hex_11.Thm_Formalism_MainNotions_J_mass_ortho_eq
import Theorems.hex_76.hex_fb.Thm_Formalism_MainNotions_J_std_ortho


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
open NumberField Formalism.HermitianLatticesTheory Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (Lv : LevelData D) (h4 : StandardLattice.Conclusion4f D Lv) (h2 : StandardLattice.VolumeEqMass₂ D)
    (hD : StandardLattice.FactDstar D) (hc : ColHyp D) (t1 : IdxColTie D) (t2 : IdxRowTie D) : LocalBesselAndTopKernel.FamilyMidVolume D := by
  intro V _ _ _ _ h L _
  refine ⟨fun hL u => ?_, fun hL => ?_⟩
  · have e := h4 hc.1 hc.2.1 u (hc.2.2 u).1 (hc.2.2 u).2
    have em : mass h L = StandardLattice.massI D D.R.k := mass_ortho_eq hL (std_ortho D.host.E D.R.k)
    rw [em, ← t1]
    exact e
  · have em : mass h L = StandardLattice.massI D D.R.r := mass_ortho_eq hL (std_ortho D.host.E D.R.r)
    have ev : D.vol (D.sp.Y 0) = StandardLattice.massI D ((sigYD D.R 0).1 + (sigYD D.R 0).2) :=
      h2.2 (D.sp.Y 0) _ _ (D.sp.Y_sig 0) (fun τ => D.Y_sigval 0 (Nat.zero_le _) τ) (two_le_signature_at_zero D.R)
    rw [signature_at_zero_sum] at ev
    rw [em, ← t2, hD, ← ev]
    rfl
end Formalism.MainNotions.J
