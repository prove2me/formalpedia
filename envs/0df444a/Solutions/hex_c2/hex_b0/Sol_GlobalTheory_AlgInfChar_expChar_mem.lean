-- Prove2me | solution 1 for GlobalTheory.AlgInfChar.expChar_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:24:34.900239+00:00
-- url     : https://prove2.me/submissions/6e983f78-9b72-4e07-99e5-a188c62bb8d5

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.AlgInfChar
theorem _root_.solution (p : ℤ × ℤ) : (expChar p : Multiplicative ℂ → ℂ) ∈ laurent :=
  Submodule.subset_span ⟨_, ⟨p, rfl⟩, rfl⟩
end GlobalTheory.AlgInfChar
