-- Prove2me | solution 1 for GlobalTheory.JumpDescent.de_rham_jump_iff_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:58:57.614296+00:00
-- url     : https://prove2.me/submissions/810ad5e5-ed82-4c2c-b8bd-f3d089eabe50

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
import Theorems.hex_e1.hex_2e.Thm_GlobalTheory_JumpDescent_FilV_eq
import Theorems.hex_7a.hex_41.Thm_GlobalTheory_JumpDescent_FilV_anti
import Theorems.hex_1a.hex_a5.Thm_GlobalTheory_JumpDescent_mem_DdR
import Theorems.hex_c0.hex_27.Thm_GlobalTheory_JumpDescent_actVdR_comp
import Theorems.hex_0e.hex_7b.Thm_GlobalTheory_JumpDescent_mem_succ_of_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpDescent
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
namespace GlobalTheory.JumpDescent
theorem _root_.solution {K K' : FinExt l} (h : K.1 ≤ K'.1) (ρ : Representation LL ↥(GK K) V)
    (u : ℤ) :
    (DdR (P.PD K') (ρ.comp (Subgroup.inclusion (GK_le h))) ⊓
        FilV (P.PD K') (LL := LL) (V := V) (u + 1) ≠
      DdR (P.PD K') (ρ.comp (Subgroup.inclusion (GK_le h))) ⊓
        FilV (P.PD K') (LL := LL) (V := V) u) ↔
    (DdR (P.PD K) ρ ⊓ FilV (P.PD K) (LL := LL) (V := V) (u + 1) ≠
      DdR (P.PD K) ρ ⊓ FilV (P.PD K) (LL := LL) (V := V) u) := by
  rw [FilV_eq P K K', FilV_eq P K K', not_iff_not]
  constructor
  · intro he
    refine le_antisymm (inf_le_inf_left _ (FilV_anti P K u)) fun x hx => ⟨hx.1, ?_⟩
    have hx' : x ∈ DdR (P.PD K') (ρ.comp (Subgroup.inclusion (GK_le h))) := by
      rw [mem_DdR]
      intro g
      rw [actVdR_comp P h]
      exact (mem_DdR P K _ x).1 hx.1 _
    exact (he.ge ⟨hx', hx.2⟩).2
  · intro he
    refine le_antisymm (inf_le_inf_left _ (FilV_anti P K u)) fun x hx => ⟨hx.1, ?_⟩
    exact mem_succ_of_fixed P h ρ u (fun y hy hy' => (he.ge ⟨hy', hy⟩).2) x hx.2 hx.1
end GlobalTheory.JumpDescent
