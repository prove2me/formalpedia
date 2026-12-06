-- Prove2me | solution 1 for GlobalTheory.NL.ExtLattice.mem_N
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:38:04.800879+00:00
-- url     : https://prove2.me/submissions/46618274-6a00-488d-8e67-36cc8a22aaa2

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_2e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrob
import Definitions.hex_24.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleComparisonOfWachBasis
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
import Definitions.hex_6f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachModuleOfXPowSmulFrobeniusGamma
import Theorems.hex_a9.hex_56.Thm_GlobalTheory_NL_ExtLattice_X_pow_dvd_entry_of_fintype
import Theorems.hex_71.hex_16.Thm_GlobalTheory_NL_ExtLattice_mem_N_of_div
import Theorems.hex_9a.hex_3a.Thm_GlobalTheory_NL_N_basis
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxHeartbeats 1600000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.ExtLattice
set_option maxHeartbeats 1600000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (M a : ℕ) (m : W.DD T), W.φD T m - m ∈ invN W T (W.Q ^ M) → W.γ T m - m ∈ aN W T letπ → W.X ^ a • m ∈ W.N T → m ∈ W.N T := by
  intro D HW F l _ K s LL h W T hT M a m hφ hγ hX
  obtain ⟨bN⟩ := GlobalTheory.NL.N_basis D HW F l K s LL h T hT
  refine mem_N_of_div W T (fun i => (bN i : W.DD T)) (fun i => (bN i).2) ?_ ?_ a ?_ M m ?_ ?_ hX
  · intro x hx
    refine ⟨fun i => bN.repr ⟨x, hx⟩ i, ?_⟩
    have h2 := congrArg Subtype.val (bN.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    exact h2.symm
  · intro u u' huu
    have e : ∑ i, u i • bN i = ∑ i, u' i • bN i := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using huu
    have := congrArg (fun x => ⇑(bN.repr x)) e
    simpa only [Module.Basis.repr_sum_self] using this
  · intro mm mm' B G G₁ Pm P₁ P₁' h1 h2 h3 h4 h5
    exact X_pow_dvd_entry_of_fintype D HW l K s LL h a mm mm' B G G₁ Pm P₁ P₁' h1 h2 h3 h4 h5
  · exact hφ
  · obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 hγ
    exact ⟨y, hy, hyx.symm⟩
