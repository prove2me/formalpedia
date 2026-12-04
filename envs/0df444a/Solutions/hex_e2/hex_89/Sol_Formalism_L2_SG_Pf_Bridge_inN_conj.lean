-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Bridge.inN_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:45:52.946342+00:00
-- url     : https://prove2.me/submissions/64d3caba-d0b9-45cd-a2bb-8cc2782e11ce

import Mathlib
import Definitions.hex_94.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeNC
import Definitions.hex_8e.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeRel
import Theorems.hex_e8.hex_6b.Thm_Formalism_L2_SG_Pf_Bridge_spanLt_map
import Theorems.hex_d3.hex_ed.Thm_Formalism_L2_SG_Pf_Bridge_fixed_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
namespace Formalism.L2.SG.Pf.Bridge
theorem _root_.solution {H Hi g : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ * Formalism.REAL.Jm ε * H = Formalism.REAL.Jm ε)
    (hHi : H * Hi = 1) (hiH : Hi * H = 1) (hHe : ∀ a, H *ᵥ F.e a = F.e a) (hHz : H *ᵥ F.z = F.z)
    (hg : InN ε F.e F.z g) : InN ε F.e F.z (H * g * Hi) := by
  have hHi' : ∀ x, H *ᵥ x = x → Hi *ᵥ x = x := fun x hx => by
    conv_lhs => rw [← hx]
    rw [Matrix.mulVec_mulVec, hiH, Matrix.one_mulVec]
  have hsub : ∀ x, (H * g * Hi - 1) *ᵥ x = H *ᵥ ((g - 1) *ᵥ (Hi *ᵥ x)) := fun x => by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.one_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ H Hi, hHi, Matrix.one_mulVec]
  obtain ⟨⟨h1, h2⟩, h3⟩ := hg
  refine ⟨⟨fun a => ?_, ?_⟩, fun y hy => ?_⟩
  · rw [hsub, hHi' _ (hHe a)]; exact spanLt_map hHe _ (h1 a)
  · rw [hsub, hHi' _ hHz]; exact spanLt_map hHe _ h2
  · rw [hsub]
    refine spanLt_map hHe _ (h3 _ fun a => ?_)
    rw [← fixed_left hH (hHe a), Matrix.mulVec_mulVec, hHi, Matrix.one_mulVec, hy a]
end Formalism.L2.SG.Pf.Bridge
