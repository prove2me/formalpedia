-- Prove2me | solution 1 for GlobalTheory.NL.Exact.finite_of_pi_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:39:53.934476+00:00
-- url     : https://prove2.me/submissions/a8c4d09e-be92-4c5b-b8ed-7fbb9db73981

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_cd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAndDecompletion
import Definitions.hex_73.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SaturatedAndIsogenyInvariant
import Definitions.hex_18.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNOfMapMemSaturatedStatement
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPowerStatement
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_16.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleSaturatedExactnessCrystalline
import Theorems.hex_f8.hex_b5.Thm_GlobalTheory_NL_Exact_smul_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.Exact
namespace GlobalTheory.NL.Exact
theorem _root_.solution {O : Type} [CommRing O] {n : ℕ} [NeZero n] {M : Type} [AddCommGroup M]
    [Module (LetA O n) M] [Module O M] [IsScalarTower O (LetA O n) M] [Module.Finite (LetA O n) M]
    (c : ℕ) (h : ∀ m : M, ((letπ : LetA O n) ^ c) • m = 0) : Module.Finite O M := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := LetA O n) (M := M)
  let S : Finset M := (Finset.univ ×ˢ Finset.range c ×ˢ s).image
    fun p => ((letE p.1 : LetA O n) * (letπ : LetA O n) ^ p.2.1) • p.2.2
  refine ⟨⟨S, eq_top_iff.2 fun x _ => ?_⟩⟩
  have hx : x ∈ Submodule.span (LetA O n) (s : Set M) := hs ▸ Submodule.mem_top
  obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.1 hx
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [smul_eq_sum c h]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2
    ⟨(i, k, m), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨hk, hm⟩⟩, rfl⟩))
end GlobalTheory.NL.Exact
