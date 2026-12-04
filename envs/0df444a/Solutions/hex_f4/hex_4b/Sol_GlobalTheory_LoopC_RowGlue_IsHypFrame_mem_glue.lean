-- Prove2me | solution 1 for GlobalTheory.LoopC.RowGlue.IsHypFrame.mem_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:37:21.039377+00:00
-- url     : https://prove2.me/submissions/079006ac-be83-4657-a7c9-7f2e5a9b8f66

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_d5.hex_cf.Thm_GlobalTheory_LoopC_RowGlue_mem_sumS
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_coords
import Theorems.hex_a3.hex_02.Thm_GlobalTheory_LoopC_RowGlue_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {r : ℕ}
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {e f : Fin r → V}
variable {A B : Fin r → FractionalIdeal (𝓞 K)⁰ K} {L : Submodule (𝓞 K) V}
namespace GlobalTheory.LoopC.RowGlue
namespace IsHypFrame
theorem _root_.solution (H : IsHypFrame h e f) (hL : ∀ w ∈ L, Mid h e f w) (v : V) :
    v ∈ sumS A e ⊔ L ⊔ sumS B f ↔ (∀ a, h (f a) v ∈ A a) ∧ (∀ a, h (e a) v ∈ B a) ∧ mid h e f v ∈ L := by
  constructor
  · intro hv
    obtain ⟨x', hx', y, hy, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.1 hx'
    obtain ⟨c, hc, rfl⟩ := (mem_sumS _ _ _).1 hx
    obtain ⟨d, hd, rfl⟩ := (mem_sumS _ _ _).1 hy
    obtain ⟨h1, h2, h3⟩ := H.coords c d (hL w hw)
    exact ⟨fun a => by rw [h1]; exact hc a, fun a => by rw [h2]; exact hd a, by rw [h3]; exact hw⟩
  · rintro ⟨h1, h2, h3⟩
    rw [decomp h e f v]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup ((mem_sumS _ _ _).2 ⟨_, h1, rfl⟩) h3)
      ((mem_sumS _ _ _).2 ⟨_, h2, rfl⟩)
end IsHypFrame
end GlobalTheory.LoopC.RowGlue
