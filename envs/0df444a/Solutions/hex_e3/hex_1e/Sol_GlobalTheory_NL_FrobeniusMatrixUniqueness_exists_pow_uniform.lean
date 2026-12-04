-- Prove2me | solution 1 for GlobalTheory.NL.FrobeniusMatrixUniqueness.exists_pow_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:52:38.689691+00:00
-- url     : https://prove2.me/submissions/6e99e869-3bfe-4549-af8c-f3cf73266318

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFreeLatticeEqWachLatticeInvertXStatement
import Definitions.hex_b5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleUniquenessCharacterisation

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
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FrobeniusMatrixUniqueness
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}
namespace GlobalTheory.NL.FrobeniusMatrixUniqueness
theorem _root_.solution {S : Submodule R M} (q : R) (w : Fin r → M) (h : ∀ k, ∃ e : ℕ, q ^ e • w k ∈ S) :
    ∃ e : ℕ, ∀ k, q ^ e • w k ∈ S := by
  choose e he using h
  refine ⟨∑ k, e k, fun k => ?_⟩
  have hk : e k ≤ ∑ k, e k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  rw [← Nat.sub_add_cancel hk, pow_add, mul_smul]
  exact S.smul_mem _ (he k)
end GlobalTheory.NL.FrobeniusMatrixUniqueness
