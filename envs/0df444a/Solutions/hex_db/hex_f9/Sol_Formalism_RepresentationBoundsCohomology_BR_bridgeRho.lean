-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.bridgeRho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:09:56.429886+00:00
-- url     : https://prove2.me/submissions/5a431682-35cc-4644-97f3-7111d1ae413c

import Definitions.hex_fe.hex_72.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_StatBridgeChiOne
import Definitions.hex_3a.hex_61.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_KeyMul
import Definitions.hex_3d.hex_cd.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_LiftBound
import Definitions.hex_8f.hex_c9.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_YGenCongr
import Definitions.hex_00.hex_c4.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_Bridge
import Theorems.hex_78.hex_24.Thm_Formalism_RepresentationBoundsCohomology_BR_colRho
import Theorems.hex_90.hex_cc.Thm_Formalism_RepresentationBoundsCohomology_BR_liftBound
import Theorems.hex_8b.hex_76.Thm_Formalism_RepresentationBoundsCohomology_BR_rowCup
import Theorems.hex_95.hex_b8.Thm_Formalism_RepresentationBoundsCohomology_BR_rowRho
import Theorems.hex_b5.hex_19.Thm_Formalism_RepresentationBoundsCohomology_BR_unrOutside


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
theorem _root_.solution : StatBridgeRho := by
  intro O _ _ _ A T' G _ _ _ _ _ M _ _ _ _ _ r χ E e₁ δ δO ι _ _ colIdx D j e' Kc k0 ℓ what₂ s
    L _ _ _ tens v₁ κ HcG Hc F Vo Io ε T₁ T₂ _ _ _ _ ρ₁ ρ₂ inc π γ lam Cs _ _ cls pr Fs Im
    hidem hE hk0 hδ hIn
  obtain ⟨htens, he₁, hK, hBK, hC3, hcont, hres, hG4, hinc, hπ, hγ, hrow, hsel⟩ := hIn
  refine ⟨fun l => liftBound O A T' G M L r χ e₁ (D (colIdx l)) (j (colIdx l)) (Kc l) ℓ
    (e' (colIdx l)) tens v₁ (κ l) htens he₁ hidem (hK l)
    (fun x hx a => by rw [hC3 l x hx a, map_zero]), ?_⟩
  refine ⟨F, HcG ⊓ ⨅ v, unrH1 _ (Io v), ?_, ?_, ?_, hsel⟩
  · intro w hw
    obtain ⟨C₁, CN2, CN, CA, CP, c1, c2, c3, hH2, hTate, hImf, hle, hF⟩ := hrow w hw
    have hcup := rowCup O A T' G M r χ E e₁ δ ι (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 (D w) (ε.comp (D w).subtype) T₁ T₂
      (resRep ρ₁ (D w)) (resRep ρ₂ (D w)) inc π γ lam C₁ CN2 CN CA CP (fun g b => hinc g b)
      (fun g m => hπ g m) hγ c1 c2 c3 hH2
    obtain ⟨B, hB1, hB2, hB3⟩ := rowRho O (D w) M (resRep (uRep O (M := M) r χ) (D w))
      (ε.comp (D w).subtype) T₁ T₂ (resRep ρ₁ (D w)) π γ C₁ CP (Hc w) (Cs w) (cls w) (pr w)
      (Fs w) (Im w)
      (Set.range (fun φ => restrictCocycles1 (uRep O (M := M) r χ) (D w)
        (colPsi (O := O) (M := M) r χ E e₁ δ (fun l => D (colIdx l)) (fun l => j (colIdx l))
          Kc k0 φ)))
      hTate hImf hle (by rintro _ ⟨φ, rfl⟩; exact hres w hw (hcont φ))
      (by rintro _ ⟨φ, rfl⟩ a ha hC; exact hcup φ a ha hC)
    exact ⟨B, hF ▸ hB1, by rw [hF]; exact hB2, fun h => hB3 _ ⟨h, rfl⟩⟩
  · intro w hw h
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw
    exact (colRho O A T' G M L r χ E e₁ δ δO ι (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 ℓ (fun l => e' (colIdx l)) tens v₁ κ
      htens he₁ hK hE hk0 hδ h l).2 (F (colIdx l)) (hBK l)
  · intro h
    exact ⟨hcont h, (Submodule.mem_iInf _).2 fun v =>
      (unrOutside O A T' G M r χ E e₁ δ ι (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 (Io v) (hG4 v)).2 h⟩
end Formalism.RepresentationBoundsCohomology.BR
