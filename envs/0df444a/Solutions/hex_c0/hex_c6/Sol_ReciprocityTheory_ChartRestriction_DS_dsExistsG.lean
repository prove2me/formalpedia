-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.dsExistsG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:57:58.401093+00:00
-- url     : https://prove2.me/submissions/0ca1ca04-3afd-4080-b09a-70f590d2464d

import Definitions.hex_f6.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Arbitrary
import Definitions.hex_8d.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Compact
import Definitions.hex_a3.hex_54.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigCas
import Definitions.hex_7c.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigKfin
import Definitions.hex_4b.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_AllSmoothOfKType
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_stdGap_of_mir
import Theorems.hex_c7.hex_60.Thm_ReciprocityTheory_ChartRestriction_DS_all_smooth_of_kType
import Theorems.hex_2b.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_exists
import Theorems.hex_61.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_exists_isPsiFor
import Theorems.hex_2d.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_isDS_compact
import Theorems.hex_67.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_isDS_sigLam
import Theorems.hex_dc.hex_df.Thm_ReciprocityTheory_ChartRestriction_DS_lowKMultOne_of_cas
import Theorems.hex_bc.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_admissible
import Theorems.hex_fd.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_casOnSmooth
import Theorems.hex_8c.hex_52.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_kfin
import Theorems.hex_ea.hex_a3.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_kfin_smooth
import Theorems.hex_93.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_lowK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hS7 : ∀ m : ℕ, S7.PsiExistsStatement m) :
    ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ), Formalism.QuantumDeterminants.IsHCParam lam →
      ∀ h : ℝ, Formalism.QuantumDeterminants.GapAtLeast ε lam h →
        max ((n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1)
          (16 * (n : ℝ) * (S7.q0 ε : ℝ) + 8 * Real.sqrt (2 * (S7.q0 ε : ℝ))) < h →
        ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)),
          Formalism.MainNotions.S.IsDS ε lam σ ∧ CasOnSmooth ε lam σ ∧
          (∀ S S' : Submodule ℂ H, Formalism.MainNotions.S.IsKTypeOf ε σ (Formalism.QuantumDeterminants.lowK ε lam) S →
            Formalism.MainNotions.S.IsKTypeOf ε σ (Formalism.QuantumDeterminants.lowK ε lam) S' → S = S') ∧
          (∀ μ : Fin n → ℝ, FiniteDimensional ℂ (sSup {S : Submodule ℂ H | Formalism.MainNotions.S.IsKTypeOf ε σ μ S} :
            Submodule ℂ H)) ∧
          (∀ S : Submodule ℂ H, FiniteDimensional ℂ S → Formalism.MainNotions.S.IsKStableOn ε σ S →
            ∀ v ∈ S, IsSmoothVecU ε σ v) := by
  intro n ε lam hlam h hh hmax
  have h1 : (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h := lt_of_le_of_lt (le_max_left _ _) hmax
  have h2 : 16 * (n : ℝ) * (S7.q0 ε : ℝ) + 8 * Real.sqrt (2 * (S7.q0 ε : ℝ)) < h :=
    lt_of_le_of_lt (le_max_right _ _) hmax
  have hgap : StdGap ε lam := stdGap_of_mir hlam hh h1
  obtain ⟨T⟩ := HW.kType_exists ε lam hlam
  rcases Nat.eq_zero_or_pos (S7.q0 ε) with hq | hq
  · have hm : min (pOf ε) (qOf ε) = 0 := hq
    have hpq : pOf ε = 0 ∨ qOf ε = 0 := by omega
    obtain ⟨σ, hDS, hcas, hK⟩ := isDS_compact hpq hlam T
    refine ⟨T.V, inferInstance, inferInstance, σ, hDS, hcas, ?_, ?_, ?_⟩
    · intro S S' hS hS'
      exact lowKMultOne_of_cas hDS hgap hcas S S' hS hS'
    · intro μ
      infer_instance
    · intro S _ _ v _
      exact all_smooth_of_kType T hDS hK v
  · have h8 : 8 * (n : ℝ) * S7.q0 ε < h := by
      have hs : 0 ≤ Real.sqrt (2 * (S7.q0 ε : ℝ)) := Real.sqrt_nonneg _
      have hn : 0 ≤ (n : ℝ) * S7.q0 ε := by positivity
      nlinarith
    obtain ⟨Ψ, hP, -⟩ := exists_isPsiFor (hS7 n) T hlam hh hq h8
    have hv₀ : T.w ≠ 0 := by
      intro h0
      have h1' := T.w_norm
      rw [h0, norm_zero] at h1'
      exact zero_ne_one h1'
    refine ⟨Hlam ε Ψ T.w, inferInstance, inferInstance, sigLam ε Ψ T.w, ?_, ?_, ?_, ?_, ?_⟩
    · exact isDS_sigLam hgap hP hv₀
    · exact sigLam_casOnSmooth hgap hP hv₀
    · intro S S' hS hS'
      obtain ⟨-, huniq⟩ := sigLam_lowK hgap hP hv₀
      rw [huniq S hS, huniq S' hS']
    · exact sigLam_admissible hgap hP hv₀
    · intro S hSf hSK v hv
      exact sigLam_kfin_smooth hgap hP hv₀ v (sigLam_kfin hgap hP hv₀ S hSf hSK hv)
end ReciprocityTheory.ChartRestriction.DS
