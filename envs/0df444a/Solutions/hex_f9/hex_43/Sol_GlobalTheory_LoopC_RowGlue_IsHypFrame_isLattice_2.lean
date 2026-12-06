-- Prove2me | solution 2 for GlobalTheory.LoopC.RowGlue.IsHypFrame.isLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:45:20.758085+00:00
-- url     : https://prove2.me/submissions/5ff6448a-c3ea-4ded-abd6-0e98d7651856

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_de.hex_97.Thm_GlobalTheory_LoopC_RowGlue_sumS_fg
import Theorems.hex_27.hex_58.Thm_GlobalTheory_LoopC_RowGlue_mem_span_sumS
import Theorems.hex_18.hex_b6.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_mid_mid
import Theorems.hex_a3.hex_02.Thm_GlobalTheory_LoopC_RowGlue_decomp
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup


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
theorem _root_.solution (H : IsHypFrame h e f) (hA : ∀ a, A a ≠ 0) (hB : ∀ a, B a ≠ 0) (hfg : L.FG)
    (hsp : ∀ w, Mid h e f w → w ∈ Submodule.span K (L : Set V)) :
    Submodule.IsLattice K (sumS A e ⊔ L ⊔ sumS B f) := by
  refine ⟨((sumS_fg A e).sup hfg).sup (sumS_fg B f), eq_top_iff.2 fun v _ => ?_⟩
  rw [decomp h e f v]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_) ?_)
    (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_)
  · exact Submodule.span_mono (le_sup_of_le_left le_sup_left : sumS A e ≤ _) (mem_span_sumS hA e a)
  · exact Submodule.span_mono (le_sup_of_le_left le_sup_right : L ≤ _) (hsp _ (H.mid_mid v))
  · exact Submodule.span_mono (le_sup_right : sumS B f ≤ _) (mem_span_sumS hB f a)
end IsHypFrame
end GlobalTheory.LoopC.RowGlue
