-- Prove2me | solution 1 for GlobalTheory.DatTransport.mem_localization_map_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T21:01:35.475324+00:00
-- url     : https://prove2.me/submissions/c7b99387-8695-43b4-b596-d7e0421ce441

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFrames
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DatTransport
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.DatTransport
theorem _root_.solution {n : ℕ} (f : (Fin n → E) ≃ₗ[E] (Fin n → E)) (q : Ideal (𝓞 E)) [q.IsPrime]
    (L : Submodule (𝓞 E) (Fin n → E)) (y : Fin n → E) :
    y ∈ Formalism.HermitianLatticesTheory.localization₂ q (L.map (f.toLinearMap.restrictScalars (𝓞 E))) ↔ f.symm y ∈ Formalism.HermitianLatticesTheory.localization₂ q L := by
  have hf : ∀ (r : 𝓞 E) (v : Fin n → E), f (r • v) = r • f v := fun r v => (f.toLinearMap.restrictScalars (𝓞 E)).map_smul r v
  constructor
  · rintro ⟨r, hr, z, hz, hzy⟩
    refine ⟨r, hr, ?_⟩
    have e1 : r • f.symm y = z := by
      apply f.injective
      rw [hf, f.apply_symm_apply]
      exact hzy.symm
    rw [e1]
    exact hz
  · rintro ⟨r, hr, hy⟩
    refine ⟨r, hr, r • f.symm y, hy, ?_⟩
    show f (r • f.symm y) = r • y
    rw [hf, f.apply_symm_apply]
end GlobalTheory.DatTransport
