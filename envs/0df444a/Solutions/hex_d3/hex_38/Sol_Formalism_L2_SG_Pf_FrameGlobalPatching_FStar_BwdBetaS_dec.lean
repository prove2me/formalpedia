-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS.dec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:09:37.98548+00:00
-- url     : https://prove2.me/submissions/6e14bb09-693a-4862-a528-322828e0b8cc

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Definitions.hex_d7.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGlob
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Theorems.hex_3c.hex_c5.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_hT_fvec_self
import Theorems.hex_e0.hex_11.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmP_comb_eq
import Theorems.hex_04.hex_c6.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmP_fvec_cs
import Theorems.hex_c5.hex_14.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmP_fvec_last

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
open OmP
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
theorem solution {TA TB : E} (A : FlagG S r TA) (B : FlagG S r TB) (hdet : (Zhat A B).det ≠ 0) {Ω : S.V}
    (hΩ : OmV A B Ω) {y : S.V} (hy : y ∈ Submodule.span E (Set.range (Sum.elim A.fvec B.fvec)))
    (h : ∀ a, S.hT (A.fvec a) y = 0) : ∃ x ∈ A.X, ∃ c : E, y = x + c • (A.z + TA • Ω) := by
  obtain ⟨κ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hy
  rw [Fintype.sum_sum_type] at h ⊢
  simp only [Sum.elim_inl, Sum.elim_inr] at h ⊢
  set yA := ∑ a, κ (Sum.inl a) • A.fvec a with hyA
  set yB := ∑ b, κ (Sum.inr b) • B.fvec b with hyB
  have hA : ∀ c, S.hT (A.fvec c) yA = if c = Fin.last r then -TA * κ (Sum.inl (Fin.last r)) else 0 := by
    intro c
    rw [hyA, map_sum]
    simp only [map_smul, smul_eq_mul, hT_fvec_self]
    rw [Finset.sum_eq_single (Fin.last r)]
    · split_ifs with h1 h2 h2 <;> simp_all [mul_comm]
    · intro b _ hb; simp [hb]
    · simp
  have hB : ∀ c, S.hT (A.fvec c) yB = - S.hT (A.fvec c) yA := by
    intro c
    have := h c
    rw [map_add] at this
    exact eq_neg_of_add_eq_zero_right this
  have hcB : ∀ i : Fin r, S.hT (A.e i) (∑ b, κ (Sum.inr b) • B.fvec b) = 0 := by
    intro i
    rw [← hyB, ← fvec_cs, hB, hA]
    simp [Fin.castSucc_ne_last]
  have hyB' := comb_eq A B hdet hΩ (fun b => κ (Sum.inr b)) hcB
  rw [← hyB] at hyB'
  have hzB : S.hT A.z yB = TA * κ (Sum.inl (Fin.last r)) := by
    rw [← fvec_last, hB, hA]; simp
  refine ⟨∑ i : Fin r, κ (Sum.inl i.castSucc) • A.e i, ?_, κ (Sum.inl (Fin.last r)), ?_⟩
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [hyB', hzB, hyA, Fin.sum_univ_castSucc]
    simp only [fvec_cs, fvec_last]
    rw [smul_add, smul_smul, mul_comm]
    abel
