-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.smul_psi_gUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:53:03.158334+00:00
-- url     : https://prove2.me/submissions/98c39546-b7fa-4899-9c66-7663bccc996e

import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Definitions.hex_48.hex_29.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TypeIIDown
import Definitions.hex_8d.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulPsiGUp
import Theorems.hex_4b.hex_73.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_pQ_ne
import Theorems.hex_45.hex_9f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_psi_smul_mat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
  [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
theorem _root_.solution {p : ℕ} (h : Res (p : W) F) (g : Matrix (Fin n) (Fin n) Qq) (w : Fin n → W) :
    (p : W) • psi (gUp p g) w = psi g w := by
  unfold gUp
  rw [psi_smul_mat, ← algebraMap_smul Qq (p : W), map_natCast, smul_smul,
    mul_inv_cancel₀ (pQ_ne (Qq := Qq) h), one_smul]
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
