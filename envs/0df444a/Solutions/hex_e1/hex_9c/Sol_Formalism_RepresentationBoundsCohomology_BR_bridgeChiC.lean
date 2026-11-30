-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.bridgeChiC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:18:13.953561+00:00
-- url     : https://prove2.me/submissions/86c89ef9-3d63-4d97-808a-a3c587ab87d3

import Definitions.hex_fe.hex_72.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_StatBridgeChiOne
import Definitions.hex_3a.hex_61.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_KeyMul
import Definitions.hex_3d.hex_cd.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_LiftBound
import Definitions.hex_8f.hex_c9.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_YGenCongr
import Definitions.hex_00.hex_c4.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_Bridge
import Theorems.hex_c9.hex_9f.Thm_Formalism_RepresentationBoundsCohomology_BR_colChiC
import Theorems.hex_10.hex_dc.Thm_Formalism_RepresentationBoundsCohomology_BR_qPlace
import Theorems.hex_45.hex_b5.Thm_Formalism_RepresentationBoundsCohomology_BR_rowTB
import Theorems.hex_b5.hex_19.Thm_Formalism_RepresentationBoundsCohomology_BR_unrOutside
import Theorems.hex_61.hex_1e.Thm_Formalism_RepresentationBoundsCohomology_BR_unrS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution : StatBridgeChiC := by
  intro O _ _ _ A T' G _ _ _ _ _ M _ _ _ _ _ r χ E e₁ δ ι _ _ colIdx D j Kc k0 ℓ cB what₂ qs
    deg cT s HcG Hc F Vo VS Io IS I γ ζ ζO n he₁ hE hk0 hIn
  obtain ⟨hrow, hq, hcont, hres, hG4, hG5, hsel⟩ := hIn
  refine ⟨F, (HcG ⊓ (⨅ v, unrH1 _ (Io v)) ⊓ ⨅ v, unrH1 _ (IS v)), ?_, ?_, ?_, ?_, hsel⟩
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hrow w hw
    exact rowTB O A T' G M r χ E e₁ δ ι (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 (D w) ℓ (cT w) cB (deg w) (Hc w) (F w) h1 h2
      (fun φ => hres w hw (hcont φ)) h3 h4
  · intro w hw
    obtain ⟨hF, a1, a2, a3, a4, a5, a6⟩ := hq w hw
    obtain ⟨-, B, b1, b2, b3⟩ := qPlace O A T' G M r χ E e₁ δ ι (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 (D w) (I w) (γ w) (ζ w)
      (ζO w) (n w) a1 a2 a3 a4 a5 a6
    exact ⟨B, hF ▸ b1, by rw [hF]; exact b2, b3⟩
  · intro w hw h
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw
    rw [colChiC O A T' G M r χ E e₁ δ ι (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 he₁ hE hk0 h l]
    exact (F (colIdx l)).zero_mem
  · intro h
    exact ⟨⟨hcont h, (Submodule.mem_iInf _).2 fun v =>
      (unrOutside O A T' G M r χ E e₁ δ ι (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 (Io v) (hG4 v)).2 h⟩,
      (Submodule.mem_iInf _).2 fun v =>
      (unrS O A T' G M r χ E e₁ δ ι (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 (IS v) (hG5 v) h).2⟩
end Formalism.RepresentationBoundsCohomology.BR
