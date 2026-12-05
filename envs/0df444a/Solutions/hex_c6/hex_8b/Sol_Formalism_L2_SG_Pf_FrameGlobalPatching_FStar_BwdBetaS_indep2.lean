-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS.indep2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:21:52.402587+00:00
-- url     : https://prove2.me/submissions/003ee6af-b4e6-4a94-8c39-d38b9f4cdf1f

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Definitions.hex_d7.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGlob
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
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
theorem solution {TA TB : E} (A : FlagG S r TA) (B : FlagG S r TB)
    (hli : LinearIndependent E (Sum.elim A.fvec B.fvec)) {l m : E} (h : l • A.z + m • B.z ∈ A.X ⊔ B.X) :
    l = 0 ∧ m = 0 := by
  obtain ⟨x, hx, x', hx', hxx⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hx
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hx'
  let κ : Fin (r + 1) ⊕ Fin (r + 1) → E :=
    Sum.elim (Fin.snoc (α := fun _ => E) (fun i => c i) (-l)) (Fin.snoc (α := fun _ => E) (fun i => d i) (-m))
  have h0 : ∑ s, κ s • Sum.elim A.fvec B.fvec s = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [κ, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last, fvec_cs, fvec_last, neg_smul]
    rw [← sub_eq_zero] at hxx
    rw [← hxx]
    abel
  have hl := Fintype.linearIndependent_iff.1 hli κ h0 (Sum.inl (Fin.last r))
  have hm := Fintype.linearIndependent_iff.1 hli κ h0 (Sum.inr (Fin.last r))
  simp only [κ, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, neg_eq_zero] at hl hm
  exact ⟨hl, hm⟩
