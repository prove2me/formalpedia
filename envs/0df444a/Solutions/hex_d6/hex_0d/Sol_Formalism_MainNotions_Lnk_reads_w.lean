-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.reads_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:37:40.44697+00:00
-- url     : https://prove2.me/submissions/efc5fd1d-cf94-4ab9-859b-e33af29b8163

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
import Theorems.hex_31.hex_36.Thm_Formalism_MainNotions_Lnk_frame_code_of_additive
import Theorems.hex_3f.hex_ed.Thm_Formalism_MainNotions_Lnk_wj_eq_wSz
import Theorems.hex_23.hex_60.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_inPhi_symm_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {D : D7} {L : SizeData₂ D} {TT : Finset D.R.A} {a : D.R.A → ℝ}
    {w : Fin D.R.m → E0 × D.R.A → ℝ} (hr : Reads L D.R.toFrame D.R.m TT a w) (j : Fin D.R.m) (x : E0 × D.R.A)
    (hx : InPhi x) : w j x = wM D (LocalQuadraticParts.wAt D (j.val + 1)) x := by
  have hγ : (tE D).symm x ∈ D.R.Psi := (inPhi_symm_iff D x).2 hx
  have hc : gcode _ ((D.eTau (D.eTau.symm ⟨(tE D).symm x, hγ⟩) : D.R.Psi) : D.R.GG) = mcode D.R.toFrame x := by
    rw [Equiv.apply_symm_apply]
    show gcode _ ((tE D).symm x) = _
    rw [← frame_code_of_additive]
    exact congrArg (mcode D.R.toFrame) ((tE D).apply_symm_apply x)
  rw [hr.hw j x _ hc, wj_eq_wSz]
  unfold wM LocalQuadraticParts.wAt
  rw [dif_pos hγ]
end Formalism.MainNotions.Lnk
