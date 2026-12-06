-- Prove2me | solution 1 for GlobalTheory.Ker.LevelMove.om_Th_phi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:39:38.687727+00:00
-- url     : https://prove2.me/submissions/8410ddf1-e04c-488f-a605-b973d0cb7995

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_55.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUniqueStatement
import Definitions.hex_6a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelTestFunctionMapLinearInjectiveEquivarStatement
import Definitions.hex_a2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLawsStatement
import Definitions.hex_db.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevelStatement
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransportStatement
import Definitions.hex_1e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FinitePointsCarryLatticeVacuumToMovedVacuumStatement
import Definitions.hex_62.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DefiniteGroupVacuumPhaseIndependentOfLatticeStatement
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RowsCongrOfTrivialAtLevelStatement
import Definitions.hex_7b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilPairLevelTrivialMapsLevelVector
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_Ker_HatLat_hatA_tens
import Theorems.hex_b7.hex_a3.Thm_GlobalTheory_Ker_LevelMove_Th_sum_heis
import Theorems.hex_97.hex_08.Thm_GlobalTheory_Ker_LevelMove_actO_neg
import Theorems.hex_61.hex_2c.Thm_GlobalTheory_Ker_LevelMove_exists_approx
import Theorems.hex_e8.hex_55.Thm_GlobalTheory_Ker_LevelMove_fmtC_mul_inv
import Theorems.hex_0c.hex_fd.Thm_GlobalTheory_Ker_LevelMove_fmtC_one
import Theorems.hex_2a.hex_50.Thm_GlobalTheory_Ker_LevelMove_fmt_mul_inv
import Theorems.hex_0a.hex_e1.Thm_GlobalTheory_Ker_LevelMove_full_smul
import Theorems.hex_bb.hex_dc.Thm_GlobalTheory_Ker_LevelMove_full_stdL
import Theorems.hex_7e.hex_e8.Thm_GlobalTheory_Ker_LevelMove_nsmul_mem_hatA
import Theorems.hex_10.hex_d4.Thm_GlobalTheory_Ker_LevelMove_nsmul_mem_tens
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_SW_Base_stdL_mem_Vset
import Theorems.hex_ad.hex_46.Thm_GlobalTheory_SW_RecSum_cong_symm
import Theorems.hex_c2.hex_87.Thm_GlobalTheory_SW_RecSum_cong_trans
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_SW_RecSum_cop_level
import Theorems.hex_f3.hex_3f.Thm_GlobalTheory_SW_RecSum_exists_reps
import Theorems.hex_d5.hex_a6.Thm_GlobalTheory_SW_RecSum_finite_J
import Theorems.hex_c5.hex_b3.Thm_GlobalTheory_SW_RecSum_isVac_unitv
import Theorems.hex_56.hex_29.Thm_GlobalTheory_SW_RecSum_near_of_mem
import Theorems.hex_4c.hex_c9.Thm_GlobalTheory_SW_RecSum_phi_eq_sum
import Theorems.hex_a5.hex_b7.Thm_GlobalTheory_SW_RecSum_unitv_proj
import Theorems.hex_f8.hex_a6.Thm_GlobalTheory_SW_level_laws
import Theorems.hex_0e.hex_df.Thm_GlobalTheory_T_adelicZakTheta_exists_unique
import Theorems.hex_be.hex_07.Thm_GlobalTheory_T_completedTensorLattice_lattice_vacuum_transport
import Theorems.hex_df.hex_23.Thm_GlobalTheory_T_definite_group_vacuum_phase_independent_of_lattice
import Theorems.hex_96.hex_f6.Thm_GlobalTheory_T_finiteAdelicLatticeTransport_laws
import Theorems.hex_0d.hex_7c.Thm_GlobalTheory_T_finitePoints_carry_latticeVacuum_to_moved_vacuum
import Theorems.hex_56.hex_6f.Thm_GlobalTheory_T_rows_congr_of_trivial_at_level
import Theorems.hex_7a.hex_18.Thm_GlobalTheory_T_self_dual_lattices_at_level
import Theorems.hex_51.hex_fd.Thm_GlobalTheory_T_thetaKernel_orthonormalFrame_inDomain_periodLinear
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.LevelMove
variable {D : D7} {S T : HSp D}
theorem solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), ∀ om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ), IsWeak C.ψ S T om → ∀ (Lv : SW.Level C.X) (hn : T.rank ≤ S.rank) (M : ℕ), IdemTwo Lv.w → 0 < M → (M : 𝓞 D.host.E) ∈ Lv.𝔪 → ∀ v₀ : Lt D.host.E T.rank → TF S.rank C.g, (∀ L ∈ Lv.lats, IsVac C.X C.bas Lv.w (tens (stdL D.host.E S.rank) (Lv.sh L)) (v₀ L)) → ∀ B, C.IsB B → ∃ (ep : GA D S → ℂ) (c : GA D T → ℂ), ∀ (h : GA D S) (Λ : Lt D.host.E S.rank) (g : GA D T) (L : Lt D.host.E T.rank), h ∈ GfC S → TrivAt S (Ideal.span {(M : 𝓞 D.host.F)}) h → Λ.FG → IsMov (fmtC S h) (stdL D.host.E S.rank) Λ → g ∈ GfC T → TrivAt T (C.under Lv) g → L.FG → IsMov (fmt T g) C.X.Λ L → ‖ep h‖ = 1 ∧ ‖c g‖ = 1 ∧ om (h, g) (C.Th (C.xB B) (Lv.phi C.bas hn v₀ C.X.Λ (stdL D.host.E S.rank))) = (ep h * c g) • (C.Th (C.xB B) (Lv.phi C.bas hn v₀ L Λ)) := by
  intro D S T C om hom Lv hn M hw hM0 hM v₀ hv₀ B hB
  have hx : C.xB B ∈ C.X.dom := ((GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).2 B hB).2.1
  obtain ⟨hX, -, -, hl, -, hd, -⟩ := level_laws D.host.E T.rank C.X C.g C.bas C.idx S.rank C.sympl C.even Lv hn
  have hS := full_stdL D.host.E S.rank
  have hSV := Base.stdL_mem_Vset (E := D.host.E) S.rank M
  have hX0 : C.X.Λ.FG ∧ _ := ⟨hX.1.1, (hl _ hX).2.1⟩
  have hone : IsMov (fmtC S 1) (stdL D.host.E S.rank) (stdL D.host.E S.rank) := by
    rw [fmtC_one]; exact (GlobalTheory.T.finiteAdelicLatticeTransport_laws D _ _ hS).2.1
  have H1 : ∀ h : GA D S, ∃ ep : ℂ, ∀ Λ : Lt D.host.E S.rank, h ∈ GfC S →
      TrivAt S (Ideal.span {(M : 𝓞 D.host.F)}) h → Λ.FG → IsMov (fmtC S h) (stdL D.host.E S.rank) Λ →
      ‖ep‖ = 1 ∧ ∀ (g : GA D T) (L : Lt D.host.E T.rank), g ∈ GfC T → TrivAt T (C.under Lv) g → L.FG →
        IsMov (fmt T g) C.X.Λ L → om (h, 1) (C.Th (C.xB B) (v₀ L)) =
          ep • (C.Th (C.xB B) (unitv (projA C.X C.bas Lv.w (tens Λ (Lv.sh L)) (v₀ L)))) := by
    intro h
    by_cases H : ∃ Λ : Lt D.host.E S.rank, h ∈ GfC S ∧ TrivAt S (Ideal.span {(M : 𝓞 D.host.F)}) h ∧ Λ.FG ∧
        IsMov (fmtC S h) (stdL D.host.E S.rank) Λ
    · obtain ⟨Λ, h1, h2, h3, h4⟩ := H
      obtain ⟨ep, hep⟩ := GlobalTheory.T.definite_group_vacuum_phase_independent_of_lattice D S T C om hom Lv hn M hw hM0 hM v₀ hv₀ B hB h Λ h1 h2 h3 h4
      refine ⟨ep, fun Λ' _ _ h3' h4' => ?_⟩
      rw [(((GlobalTheory.T.finiteAdelicLatticeTransport_laws D _ _ hS).2.2.2 _ _ (fmtC_mul_inv S h)).2 Λ h3 h4).2.2.1 Λ' h3' h4']
      exact hep
    · exact ⟨1, fun Λ h1 h2 h3 h4 => (H ⟨Λ, h1, h2, h3, h4⟩).elim⟩
  have H2 : ∀ g : GA D T, ∃ c : ℂ, ∀ L : Lt D.host.E T.rank, g ∈ GfC T → TrivAt T (C.under Lv) g → L.FG →
      IsMov (fmt T g) C.X.Λ L →
      ‖c‖ = 1 ∧ om (1, g) (C.Th (C.xB B) (v₀ C.X.Λ)) = c • C.Th (C.xB B) (v₀ L) := by
    intro g
    by_cases H : ∃ L : Lt D.host.E T.rank, g ∈ GfC T ∧ TrivAt T (C.under Lv) g ∧ L.FG ∧ IsMov (fmt T g) C.X.Λ L
    · obtain ⟨L, h1, h2, h3, h4⟩ := H
      have hL : L ∈ Lv.lats := ((GlobalTheory.T.self_dual_lattices_at_level D S T C).2 Lv g L h3 h4).2.1 h2
      have hm := ((GlobalTheory.T.finiteAdelicLatticeTransport_laws D _ _ hX0).2.2.2 _ _ (fmt_mul_inv T g)).2 L h3 h4
      have hc : conjI Lv.𝔪 ≠ ⊥ := fun e => Lv.proper (by
        have := Lv.cop
        rwa [e, ← Ideal.zero_eq_bot, isCoprime_zero_right, Ideal.isUnit_iff] at this)
      obtain ⟨c, hc⟩ := GlobalTheory.T.finitePoints_carry_latticeVacuum_to_moved_vacuum D S T C om hom Lv.w Lv.w_int Lv.w_tr hw M _ hSV _ hSV _ _ (hl _ hX).1
        (hl _ hL).1 1 (one_mem _) g h1 hone (hm.2.2.2.2 _ _ Lv.ne_bot hc).2.1 _ _ (hv₀ _ hX) (hv₀ _ hL) B hB
      refine ⟨c, fun L' _ _ h3' h4' => ?_⟩
      rw [hm.2.2.1 L' h3' h4']
      exact hc
    · exact ⟨1, fun L h1 h2 h3 h4 => (H ⟨L, h1, h2, h3, h4⟩).elim⟩
  choose ep hep using H1
  choose c hc using H2
  refine ⟨ep, c, fun h Λ g L h1 h2 h3 h4 g1 g2 g3 g4 => ⟨(hep h Λ h1 h2 h3 h4).1, (hc g L g1 g2 g3 g4).1, ?_⟩⟩
  have hL : L ∈ Lv.lats := ((GlobalTheory.T.self_dual_lattices_at_level D S T C).2 Lv g L g3 g4).2.1 g2
  have hΛ : Λ ∈ Vset D.host.E S.rank M := (GlobalTheory.T.self_dual_lattices_at_level D S T C).1 M h Λ hM0 h2 h3 h4
  have hΛ0 : Λ.FG ∧ _ := ⟨h3, (((GlobalTheory.T.finiteAdelicLatticeTransport_laws D _ _ hS).2.2.2 _ _ (fmtC_mul_inv S h)).2 Λ h3 h4).1⟩
  have hm := ((GlobalTheory.T.finiteAdelicLatticeTransport_laws D _ _ hX0).2.2.2 _ _ (fmt_mul_inv T g)).2 L g3 g4
  have h𝔠 : Ideal.span {2} * conjI Lv.𝔪 ≠ ⊥ := fun e => Lv.proper (by
    have := RecSum.cop_level Lv
    rwa [e, ← Ideal.zero_eq_bot, isCoprime_zero_left, Ideal.isUnit_iff] at this)
  have hL0 := full_smul ⟨g3, hm.1⟩ h𝔠
  have hmov := (GlobalTheory.T.completedTensorLattice_lattice_vacuum_transport D S T C h g _ _ _ _ h4 (hm.2.2.2.2 _ _ h𝔠 h𝔠).1).1
  have hV0 := RecSum.isVac_unitv C.idx C.sympl C.even hSV (hl _ hX).1 (hv₀ _ hX)
  have hV := RecSum.isVac_unitv C.idx C.sympl C.even hΛ (hl _ hL).1 (hv₀ _ hL)
  have e0 : unitv (projA C.X C.bas Lv.w (tens (stdL D.host.E S.rank) (Lv.sh C.X.Λ)) (v₀ C.X.Λ)) = v₀ C.X.Λ := by
    rw [(RecSum.unitv_proj C.idx C.sympl C.even hSV (hl _ hX).1 (hv₀ _ hX) (hv₀ _ hX)).2, (hv₀ _ hX).2.1]
    simp
  have t0 : C.IsTh (C.Th (C.xB B) (v₀ C.X.Λ)) := (GlobalTheory.T.adelicZakTheta_exists_unique D S T C _ hx _ (hv₀ _ hX).1).1.1
  have t1 := (GlobalTheory.T.adelicZakTheta_exists_unique D S T C _ hx _ hV.1).1.1
  have key : om (h, g) (C.Th (C.xB B) (v₀ C.X.Λ)) = (ep h * c g) •
      C.Th (C.xB B) (unitv (projA C.X C.bas Lv.w (tens Λ (Lv.sh L)) (v₀ L))) := by
    rw [show ((h, g) : GA D S × GA D T) = (h, 1) * (1, g) by simp, map_mul, Module.End.mul_apply,
      (hc g L g1 g2 g3 g4).2, map_smul, (hep h Λ h1 h2 h3 h4).2 g L g1 g2 g3 g4, smul_smul, mul_comm]
  haveI := RecSum.finite_J Lv
  haveI : Fintype Lv.J := Fintype.ofFinite _
  obtain ⟨f, f1, f2, f3, -⟩ := RecSum.exists_reps C.idx C.sympl C.even hn hM hSV (RecSum.near_of_mem hX)
  have hu : ∀ i, actO S T h g (finW S T (f i)) ∈ hatA S T (tens Λ ((Ideal.span {2} * conjI Lv.𝔪) • L)) := fun i =>
    (hmov _).2 ⟨_, ((HatLat.hatA_tens D S T C _ _ hS (full_smul hX0 h𝔠)).2.1 _).2 (f1 i), rfl⟩
  choose f' f1' u' hu' eu er using fun i => exists_approx C hΛ0 hL0 t1 (hu i) hM0
  have hcong : ∀ i k, Cong C.X Lv.𝔪 (f' i k) (f i k) := fun i =>
    GlobalTheory.T.rows_congr_of_trivial_at_level D S T C Lv hn M hw hM0 hM h Λ g L h1 h2 h3 h4 g1 g2 g3 g4 _ _ (by
      rw [eu i, sub_add_cancel_left]
      exact neg_mem (nsmul_mem_hatA (fun y hy => nsmul_mem_tens hM hy) (hu' i)))
  rw [RecSum.phi_eq_sum C.idx C.sympl C.even hn hM hSV hX v₀ hV0 f f1 f2 f3,
    RecSum.phi_eq_sum C.idx C.sympl C.even hn hM hΛ hL v₀ hV f' f1'
      (fun i j e => f2 i j fun k => RecSum.cong_trans (RecSum.cong_symm (hcong i k))
        (RecSum.cong_trans (e k) (hcong j k)))
      (fun y hy => (f3 y hy).imp fun i e k => RecSum.cong_trans (e k) (RecSum.cong_symm (hcong i k))),
    Th_sum_heis C hx _ _ hV0.1, Th_sum_heis C hx _ _ hV.1, e0, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hom.om_heis h g _ _ t0, key, actO_neg, hd _ _ (hcong i), er i, smul_comm (ep h * c g)]
  congr 1
  exact (FinTranslate.heisL S T C.ψ _).map_smul _ _
