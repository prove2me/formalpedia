-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Asm.pull_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:49:45.546324+00:00
-- url     : https://prove2.me/submissions/b41dc5a0-fdca-48fd-93ea-b30f380a7cad

import Definitions.hex_fa.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_PiZLin
import Definitions.hex_6c.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_ContinuousLin
import Theorems.hex_d8.hex_09.Thm_PositivityTheory_RgUd_T_Nil_Asm_bz_add
import Theorems.hex_a3.hex_48.Thm_PositivityTheory_RgUd_T_Nil_Asm_bz_sub
import Theorems.hex_a5.hex_e4.Thm_PositivityTheory_RgUd_T_Nil_Asm_bz_smul
import Theorems.hex_35.hex_34.Thm_PositivityTheory_RgUd_T_Nil_Asm_z_bz
import Theorems.hex_50.hex_51.Thm_PositivityTheory_RgUd_T_Nil_Asm_comp_sig_mem
import Theorems.hex_83.hex_12.Thm_PositivityTheory_RgUd_T_Nil_Asm_pull_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_4f.Thm_PositivityTheory_RgUd_T_Nil_Asm_piZ_lin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k}
variable [CharZero k]
namespace PositivityTheory.RgUd.T.Nil.Asm
theorem _root_.solution {n : ℕ} (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z) (t : kˣ) (ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ)
    (h : Supp ξ (Bz Z ×ˢ Set.univ)) : Supp (pull Z t ξ) (Bz Z ×ˢ Set.univ) := by
  obtain ⟨L, hL, hLZ, -, -⟩ := piZ_lin k Z hZ
  intro f hf hvan
  rw [pull_apply]
  have hf' : f ∈ locallyConstantCompactSupport (Sp k n) ℂ ℂ ∧ Function.support f ⊆ Set.univ := hf
  refine h (f ∘ sig Z t) (show f ∘ sig Z t ∈ locallyConstantCompactSupport (Sp k n) ℂ ℂ ∧
    Function.support (f ∘ sig Z t) ⊆ Set.univ from ⟨comp_sig_mem Z hZ t hf'.1, Set.subset_univ _⟩) ?_
  intro p hp
  refine hvan _ ⟨?_, Set.mem_univ _⟩
  rw [sig_eq Z L hL]
  exact bz_add (z_bz hZ (hLZ _)) (bz_smul _ (bz_sub hp.1 (z_bz hZ (hLZ _))))
end PositivityTheory.RgUd.T.Nil.Asm
