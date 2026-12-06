-- Prove2me | solution 1 for GlobalTheory.T.infinite_count_of_depth
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:04:43.80431+00:00
-- url     : https://prove2.me/submissions/09e7bfdc-e4e3-4ea4-abf7-cf8c62e63391

import Mathlib
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCountOfDepth
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_5b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCountOfDepthStatement
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Theorems.hex_db.hex_03.Thm_GlobalTheory_ChiGrid_Chars_basePlace_not_mem_chiGridBadPlaces
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_ChiGrid_Places_mem_S0_of_sum_eq
import Theorems.hex_6e.hex_a6.Thm_GlobalTheory_ChiGrid_S1_mem_OmF
import Theorems.hex_c6.hex_39.Thm_GlobalTheory_ChrEqUnique_isUnitary_of_chrEq
import Theorems.hex_28.hex_bd.Thm_GlobalTheory_FrameDepth_HasDepth_mul_glLatCong
import Theorems.hex_22.hex_03.Thm_GlobalTheory_FrameDepth_invT_mem_of_dual
import Theorems.hex_f1.hex_9b.Thm_GlobalTheory_FrameDepth_mem_glLatCong_of_smul
import Theorems.hex_4a.hex_a0.Thm_GlobalTheory_FunObj_GivenAdm_givenLevel_open
import Theorems.hex_81.hex_7e.Thm_GlobalTheory_FunObj_GivenAdm_givenStage_isAdmissible
import Theorems.hex_be.hex_8a.Thm_GlobalTheory_FunObj_Good_badInt_notMem
import Theorems.hex_7d.hex_c2.Thm_GlobalTheory_FunObj_Good_condLE_loc
import Theorems.hex_36.hex_c8.Thm_GlobalTheory_FunObj_Good_condLE_pow
import Theorems.hex_54.hex_b4.Thm_GlobalTheory_FunObj_Good_hasConductor_psiAt
import Theorems.hex_9b.hex_1f.Thm_GlobalTheory_FunObj_Good_isEquiv_Kw
import Theorems.hex_e2.hex_28.Thm_GlobalTheory_FunObj_Good_isUnram_loc
import Theorems.hex_a5.hex_06.Thm_GlobalTheory_FunObj_Good_locPl_cases
import Theorems.hex_98.hex_25.Thm_GlobalTheory_FunObj_Good_natCast_mem_under
import Theorems.hex_b0.hex_5d.Thm_GlobalTheory_FunObj_Good_under_injOn
import Theorems.hex_3c.hex_7b.Thm_GlobalTheory_FunObj_canFlip_flipOrder
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_FunObj_depthAt_w
import Theorems.hex_4e.hex_ab.Thm_GlobalTheory_FunObj_flipStage_path_level
import Theorems.hex_85.hex_0c.Thm_GlobalTheory_FunObj_hasConductor_inv
import Theorems.hex_d3.hex_eb.Thm_GlobalTheory_FunObj_isNatDatum_sliceB
import Theorems.hex_2d.hex_da.Thm_GlobalTheory_FunObj_isUnif_unifAt
import Theorems.hex_b9.hex_a9.Thm_GlobalTheory_FunObj_isUnitVol_unitVol
import Theorems.hex_3b.hex_59.Thm_GlobalTheory_FunObj_oneCoset
import Theorems.hex_62.hex_48.Thm_GlobalTheory_FunObj_squareFlip_zero
import Theorems.hex_d0.hex_00.Thm_GlobalTheory_IdemSupport_isConjPl_iff
import Theorems.hex_72.hex_15.Thm_GlobalTheory_IdemSupport_under_cP
import Theorems.hex_f0.hex_2e.Thm_GlobalTheory_LiftLower_Q_base
import Theorems.hex_08.hex_39.Thm_GlobalTheory_PrimFrameMove_exists_glLatCong_move
import Theorems.hex_e6.hex_f7.Thm_GlobalTheory_RowClaim_Test_pde_ne_q
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_f5.hex_27.Thm_GlobalTheory_SplitFlip_FourierDepth_fourier_exchange
import Theorems.hex_9f.hex_fe.Thm_GlobalTheory_SplitFlip_FourierDepth_mem_matLat_smul_stdLat
import Theorems.hex_fe.hex_1f.Thm_GlobalTheory_SplitFlip_Grid_alpha_div_beta
import Theorems.hex_48.hex_d9.Thm_GlobalTheory_SplitFlip_Model_isPrimFrame_mul
import Theorems.hex_63.hex_20.Thm_GlobalTheory_SplitFlip_apow_of_valuation_eq_one
import Theorems.hex_63.hex_b4.Thm_GlobalTheory_SplitFlip_condLE_of_isUnram
import Theorems.hex_33.hex_f1.Thm_GlobalTheory_SplitFlip_dualLat_diagLat
import Theorems.hex_54.hex_cc.Thm_GlobalTheory_SplitFlip_gdet_mul
import Theorems.hex_59.hex_b8.Thm_GlobalTheory_SplitFlip_isOpen_map_invT
import Theorems.hex_91.hex_6b.Thm_GlobalTheory_SplitFlip_latA_blockLat
import Theorems.hex_47.hex_58.Thm_GlobalTheory_SplitFlip_mem_matLat_stdLat
import Theorems.hex_88.hex_ff.Thm_GlobalTheory_SplitFlip_rank_eq_card_iff_exists_frameMatrixFirstColumnBlock
import Theorems.hex_37.hex_7e.Thm_GlobalTheory_SplitFlip_smul_diagLat
import Theorems.hex_94.hex_5e.Thm_GlobalTheory_SplitFlip_splitTheta_fFun_frameFirstBlock_mul
import Theorems.hex_9b.hex_13.Thm_GlobalTheory_SplitWeil_Model_isCompact_int
import Theorems.hex_88.hex_5c.Thm_GlobalTheory_SplitWeil_Model_isOpen_int
import Theorems.hex_06.hex_18.Thm_GlobalTheory_SplitWeil_Model_secondCountable_and_t2_local_field
import Theorems.hex_08.hex_cf.Thm_GlobalTheory_SumCount_infCountK_of
import Theorems.hex_c8.hex_52.Thm_GlobalTheory_T_datumCountBound_largeData
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_T_pureTensorCountBound_of_cosetDepthBound
import Theorems.hex_79.hex_2a.Thm_P2M_GlobalTheory_SplitFlip_IsRightTranslationIsometric_cond__7d1c9e0e004a
import Theorems.hex_44.hex_22.Thm_ResidueCardinalityNilpotence_GlobalTheory_CompanionTheory_VolVal_givenLevel_KO
import Theorems.hex_8b.hex_ee.Thm_ResidueCardinalityNilpotence_GlobalTheory_CompanionTheory_VolVal_sig_nonneg
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
variable (D)
end GlobalTheory.ChiGrid
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
variable (D)
end GlobalTheory.ChiGrid
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.FunObj.Good
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
open GlobalTheory.HalfCompare (badInt exists_prime_under mem_of_dvd not_mem_of_coprime)
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA (Dinv xi_mem_Dinv int_of_xi normCc_mem_AA int_of_mem_b)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
  GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}
theorem isGood_of_notMem {μ₀ : T} (hL : L.Is μ₀) {G : GridData L sc} (W : G.Weil) {t : T} {w : Pl D.host.E}
    (hw : w ∈ locPl G t) (hb : ((badInt D : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal) :
    (locGrid G t w).IsGood (unifAt w) (psiAt W w) (depthAt G w) := by
  have hη : IsUnram (locGrid G t w).eta := isUnram_loc.2 (L.C.isEta.unr w)
  refine ⟨D.R.t_odd, odd_sLen D, hη, fun i hi j hj => ?_⟩
  replace hi : i < D.R.m := hi
  replace hj : j < D.R.m := hj
  have i1 : 1 ≤ D.R.m - i := by omega
  have i2 : D.R.m - i ≤ D.R.m := by omega
  have hμ := L.C.isMu0 ⟨j, hj⟩
  have emu : (locGrid G t w).mu (j + 1) = (L.C.mu0 ⟨j, hj⟩).loc w * (L.xiH t).loc w := by
    change (muBase L (j + 1) * L.xiH t).loc w = _
    rw [muBase, dif_pos hj]
    rfl
  have echi : (locGrid G t w).chi ((locGrid G t w).m - i) = (G.ch.chiH (D.R.m - i)).loc w := rfl
  have enu : ∀ x, ((locGrid G t w).alpha i j / (locGrid G t w).beta i j) x =
      (L.C.mu0 ⟨j, hj⟩).loc w x * (L.xiH t).loc w x / (G.ch.chiH (D.R.m - i)).loc w x := fun x => by
    rw [Grid.alpha_div_beta, Grid.nu, emu, echi]
    rfl
  have h1 : 1 ≤ depthAt G w := le_max_right _ _
  have hμ1 : w.under (𝓞 D.host.F) ∉ S1 D → (L.C.mu0 ⟨j, hj⟩).UnrAt w := fun h => hμ.unr w fun k hk => h (by
    rw [S1_mem_OmF, natCast_mem_under, natCast_mem_under]
    fin_cases k
    · exact .inl hk
    · exact .inr (.inl hk))
  have key : ¬ IsUnram ((locGrid G t w).alpha i j / (locGrid G t w).beta i j) ∧
      CondLE (unifAt w) (depthAt G w) ((G.ch.chiH (D.R.m - i)).loc w) := by
    have hun : IsUnram ((locGrid G t w).alpha i j / (locGrid G t w).beta i j) → ∀ x, IsUnitAt w x →
        (L.C.mu0 ⟨j, hj⟩).loc w x * (L.xiH t).loc w x = (G.ch.chiH (D.R.m - i)).loc w x := fun h x hx =>
      div_eq_one.1 ((enu x).symm.trans (h x ((isEquiv_Kw w).eq_one_iff_eq_one.2 hx)))
    rcases locPl_cases hw with ⟨a, b⟩ | ⟨a, b, c⟩
    · rcases G.pl.mem_S0_of_sum_eq.1 a with a0 | a1
      · obtain ⟨l1, l2⟩ := G.ch.lev0 _ i1 i2 w a0
        have hξ : (L.xiH t).UnrAt w := by
          by_contra h
          rcases (hL.Q_ram t w).1 h with h | ⟨P, hP, h⟩
          · exact G.pl.levelPlace_ne_basePlace t w h a0
          · exact G.pl.levelPlace_ne_basePlace t P hP (by
              rw [← a0, (GlobalTheory.IdemSupport.isConjPl_iff _ _).1 h, GlobalTheory.IdemSupport.under_cP])
        exact ⟨fun h => l2 fun x hx => by
          rw [← hun h x hx, hμ1 (a0 ▸ G.ch.basePlace_not_mem_chiGridBadPlaces) x hx, hξ x hx, one_mul], condLE_loc l1 h1⟩
      · obtain ⟨l1, l2⟩ := G.ch.lev1 _ i1 i2 w a1
        refine ⟨fun h => l2 fun x hx hx' => by
          rw [← hun h x hx, hμ.tame w x hx hx', hL.xi_tame t w x hx hx', one_mul], condLE_loc l1 ?_⟩
        have := (depthAt_w G a).2
        rw [← b, Places.depth, if_neg fun e : _ = G.pl.v0 => G.ch.basePlace_not_mem_chiGridBadPlaces (e ▸ a1)] at this
        exact this.ge
    · have hχ := G.ch.unr _ i1 i2 w a
      refine ⟨fun h => (hL.Q_ram t w).2 (.inl c) fun x hx => ?_, condLE_of_isUnram _ _ (isUnram_loc.2 hχ)⟩
      have := hun h x hx
      rwa [hμ1 (fun h => a (G.pl.mem_S0_of_sum_eq.2 (.inr h))) x hx, hχ x hx, one_mul] at this
  refine ⟨isUnif_unifAt w, hasConductor_psiAt W hb, key.1, fun x => ?_, h1, ?_, ?_⟩
  · have u1 : ‖((L.C.mu0 ⟨j, hj⟩).loc w x : ℂ)‖ = 1 := hμ.unitary _
    have u2 : ‖((L.xiH t).loc w x : ℂ)‖ = 1 := GlobalTheory.ChrEqUnique.isUnitary_of_chrEq D _ _ (hL.xi t) _
    have u3 : ‖((G.ch.chiH (D.R.m - i)).loc w x : ℂ)‖ = 1 :=
      GlobalTheory.ChrEqUnique.isUnitary_of_chrEq D _ _ (G.ch.chi_eq _ i1 i2) _
    rw [enu, Units.val_div_eq_div_val, Units.val_mul, norm_div, norm_mul, u1, u2, u3, one_mul, div_one]
  · rw [Grid.alpha, emu]
    exact ((condLE_loc (hμ.tame w) h1).mul (condLE_loc (hL.xi_tame t w) h1)).mul (condLE_pow hη _)
  · exact key.2.mul (condLE_pow hη _)
end GlobalTheory.FunObj.Good
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.FunObj.Good
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
open GlobalTheory.HalfCompare (badInt exists_prime_under mem_of_dvd not_mem_of_coprime)
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA (Dinv xi_mem_Dinv int_of_xi normCc_mem_AA int_of_mem_b)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
  GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}
theorem locGrid_isGood {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T} (hL : L.Is μ₀) (G : GridData L sc)
    (W : G.Weil) (t : T) (hde : Nat.Coprime D.host.pde (D.host.QS * D.host.q) ∧ Nat.Coprime D.host.pde' (D.host.QS * D.host.q))
    (hc : ∀ P ∈ L.Q t, ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal) :
    (∀ w ∈ locPl G t, (locGrid G t w).IsGood (unifAt w) (psiAt W w) (depthAt G w)) ∧
      Set.InjOn (fun w : Pl D.host.E => w.under (𝓞 D.host.F)) (locPl G t) :=
  ⟨fun _ hw => isGood_of_notMem hL W hw (badInt_notMem hL hde hc hw), under_injOn hL G t⟩
end GlobalTheory.FunObj.Good
end
end
section
open Matrix MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model ValuativeRel
open scoped Pointwise
noncomputable section
namespace GlobalTheory.FrameDepth
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*} [Fintype D] [DecidableEq D]
theorem hasDepth_phiA (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [MeasurableSpace k] [BorelSpace k] (A A' D : Type) [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype D] [DecidableEq D] (μ : Measure (GL A' k)) [hμ : μ.IsHaarMeasure] (σ : A ⊕ A' ≃ D) (ν : kˣ →* ℂˣ)
    (ϖ : kˣ) (e : ℕ) (c : D → kˣ) (Ψ : Matrix A' D k → ℂ) (hϖ : IsUnif ϖ) (he : 1 ≤ e) (hν : CondLE ϖ e ν)
    (hΨ : HasDepth ϖ e (diagLat c) Ψ) :
    HasDepth ϖ e (latA ϖ e (diagLat c)) (phiA μ σ ν ϖ e (diagLat c) Ψ) := by
  have hlt : valuation k ((ϖ ^ e : kˣ) : k) < 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact pow_lt_one₀ zero_le' (hϖ ▸ uniformizer_lt_one) (by omega)
  have key : ∀ X Z : Matrix A D k, IsPrimFrame (latA ϖ e (diagLat c)) X →
      Z ∈ matLat A (ϖ ^ e • latA ϖ e (diagLat c)) → ∃ κ ∈ glLatCong (ϖ ^ e) (latA ϖ e (diagLat c)),
        X + Z = X * κ.val := by
    rw [latA, dualLat_diagLat, smul_diagLat]
    exact GlobalTheory.PrimFrameMove.exists_glLatCong_move k A D _ _ hlt
  have prim : ∀ X Z : Matrix A D k, IsPrimFrame (latA ϖ e (diagLat c)) X →
      Z ∈ matLat A (ϖ ^ e • latA ϖ e (diagLat c)) → IsPrimFrame (latA ϖ e (diagLat c)) (X + Z) := by
    intro X Z hX hZ
    obtain ⟨κ, hκ, h⟩ := key X Z hX hZ
    rw [h]
    exact GlobalTheory.SplitFlip.Model.isPrimFrame_mul hX κ hκ.1
  refine ⟨fun X hX => if_neg fun h => hX h.2.1, fun X Z hZ => ?_⟩
  by_cases hX : IsPrimFrame (latA ϖ e (diagLat c)) X
  · unfold phiA
    rw [if_pos hX, if_pos (prim X Z hX hZ)]
    obtain ⟨κ, hκ, h⟩ := key X Z hX hZ
    obtain ⟨h1, h2⟩ := invT_mem_of_dual (mem_glLatCong_of_smul hκ)
    obtain ⟨g, rfl⟩ := (rank_eq_card_iff_exists_frameMatrixFirstColumnBlock σ X).1 hX.1
    have h3 : X0 k σ * (invT g).val * κ.val = X0 k σ * (invT (g * invT κ)).val := by
      rw [map_mul, invT_invT, Units.val_mul, Matrix.mul_assoc]
    have hf := @splitTheta_fFun_frameFirstBlock_mul k _ _ _ _ A A' D _ _ _ _ _ _ _ _ μ hμ σ ν Ψ
    rw [h, h3, hf, hf, gdet_mul, map_mul, apow_mul, hν _ h2, apow_of_valuation_eq_one h2.1,
      mul_one, mul_one]
    congr 1
    simp only [smallF, Units.val_mul, ← Matrix.mul_assoc, HasDepth.mul_glLatCong hΨ h1]
  · have hX' : ¬ IsPrimFrame (latA ϖ e (diagLat c)) (X + Z) := fun h => hX (by
      simpa using prim _ (-Z) h (neg_mem hZ))
    unfold phiA
    rw [if_neg hX, if_neg hX']
end GlobalTheory.FrameDepth
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
section Flip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k] {G : Grid k}
theorem isNatDatum_squareFlip {A A' Dd : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype Dd]
    [DecidableEq Dd] (μ : Measure (GL A' k)) [μ.IsHaarMeasure] (σ : A ⊕ A' ≃ Dd) {ψ : AddChar k Circle} (ν : kˣ →* ℂˣ)
    {ϖ : kˣ} {e : ℕ} (P : Finset Dd) (hϖ : IsUnif ϖ) (hψ : HasConductor ψ 1) (he : 1 ≤ e) (hν : CondLE ϖ e ν)
    {Φ : Matrix A' Dd k → ℂ} (hΦ : IsNatDatum ϖ e Φ) : IsNatDatum ϖ e (squareFlip μ σ ψ ν ϖ e P Φ) := by
  have h1 := (FourierDepth.fourier_exchange k A' Dd ψ ϖ e P hϖ hψ).1 Φ hΦ
  have h2 := @FrameDepth.hasDepth_phiA k _ _ _ _ _ _ A A' Dd _ _ _ _ _ _ μ (by assumption) σ ν ϖ e (blockUnits ϖ e P) _ hϖ he hν h1
  have h3 : HasDepth ϖ e (blockLat ϖ e Pᶜ) (phiA μ σ ν ϖ e (blockLat ϖ e P) (fourierSum ψ ϖ e P Φ)) := by
    rw [← latA_blockLat]; exact h2
  exact (FourierDepth.fourier_exchange k A Dd ψ⁻¹ ϖ e Pᶜ hϖ (hasConductor_inv hψ)).2 _ h3
end Flip
end GlobalTheory.FunObj
end
end
section
open MeasureTheory ValuativeRel Matrix
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace Grid
variable (G : Grid k)
section
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end
end Grid
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n] [Fintype n]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable [MeasurableSpace k] [BorelSpace k]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable [MeasurableSpace k] [BorelSpace k]
end GlobalTheory.SplitFlip
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
section Flip2
open scoped Pointwise
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k] {G : Grid k}
theorem isTensor_flipTensor {ψ : AddChar k Circle} {ϖ : kˣ} {e : ℕ} (hϖ : IsUnif ϖ) (hψ : HasConductor ψ 1) (he : 1 ≤ e)
    {i j : ℕ} (hν : CondLE ϖ e (G.nu i j)) {J : G.Level} (hJ : IsOpen (J (i, j) : Set (GL (Fin (G.rank (i, j))) k)))
    (hK : J (i, j) ≤ KO k _) {γ : List Edge} (h1 : Edge.theta i j ∈ γ) (h2 : Edge.ex i j ∈ γ) {T : G.Args → ℂ}
    (hT : G.IsTensor ϖ e γ T) : G.IsTensor ϖ e (flipPath i j γ) (G.flipTensor .one ψ ϖ e i j J T) := by
  have hJ' := isOpen_map_invT hJ hK
  haveI := isHaarMeasure_haarVol hJ'.1 hJ'.2
  have hne : Edge.theta i j ≠ Edge.ex i j := by simp
  have hN : ∀ x, IsNatDatum ϖ e (squareFlip (haarVol ((J (i, j)).map invT)) (stdSplit (G.rank_square i j)) ψ (G.nu i j) ϖ e
      (Assignment.one.block _ _) (G.sliceB i j T x)) := fun x =>
    isNatDatum_squareFlip _ _ _ _ hϖ hψ he hν (isNatDatum_sliceB hT h1 h2 x)
  have hfl : ∀ x, G.flipTensor .one ψ ϖ e i j J T x = squareFlip (haarVol ((J (i, j)).map invT))
      (stdSplit (G.rank_square i j)) ψ (G.nu i j) ϖ e (Assignment.one.block _ _) (G.sliceB i j T x) (G.joinA i j x) :=
    fun _ => rfl
  have m1 : Edge.ex i (j + 1) ∈ flipPath i j γ := List.mem_map.2 ⟨_, h1, by simp⟩
  have m2 : Edge.theta (i + 1) j ∈ flipPath i j γ := List.mem_map.2 ⟨_, h2, by simp⟩
  have mo : ∀ b ∈ γ, b ≠ .theta i j → b ≠ .ex i j → b ∈ flipPath i j γ := fun b hb hb1 hb2 =>
    List.mem_map.2 ⟨b, hb, by simp [hb1, hb2]⟩

  have hs0 : ∀ x : G.Args, ∀ b ∈ γ, b ≠ .theta i j → b ≠ .ex i j → x b ∉ matLat _ (SplitFlip.stdLat k _) →
      G.sliceB i j T x = 0 := fun x b hb hb1 hb2 hx => funext fun Z =>
    hT.2.1 _ b hb (by simpa [Function.update_of_ne hb1, Function.update_of_ne hb2] using hx)
  refine ⟨fun x y hxy => ?_, fun x b hb hx => ?_, fun x z hz => ?_⟩
  · have e1 : G.sliceB i j T x = G.sliceB i j T y := funext fun Z => hT.1 fun b hb => by
      by_cases hb2 : b = .ex i j
      · subst hb2; simp
      · by_cases hb1 : b = .theta i j
        · subst hb1; simp [Function.update_of_ne hne]
        · simp only [Function.update_of_ne hb2, Function.update_of_ne hb1]
          exact hxy b (mo b hb hb1 hb2)
    have e2 : G.joinA i j x = G.joinA i j y := by
      simp only [Grid.joinA, hxy _ m1, hxy _ m2]
    rw [hfl, hfl, e1, e2]
  · rw [hfl]
    have hcase : b = .ex i (j + 1) ∨ b = .theta (i + 1) j ∨ (b ∈ γ ∧ b ≠ .theta i j ∧ b ≠ .ex i j) := by
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
      split_ifs with k1 k2
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨hb₀, k1, k2⟩)
    rcases hcase with rfl | rfl | ⟨hb₀, hb1, hb2⟩
    · refine (hN x).1 _ fun H => hx ?_
      rw [mem_matLat_stdLat] at H ⊢
      intro r s
      simpa [Grid.joinA] using H r (Sum.inl s)
    · refine (hN x).1 _ fun H => hx ?_
      rw [mem_matLat_stdLat] at H ⊢
      intro r s
      simpa [Grid.joinA] using H s (Sum.inr r)
    · rw [hs0 x b hb₀ hb1 hb2 hx, squareFlip_zero]
      rfl
  · have e1 : G.sliceB i j T (x + z) = G.sliceB i j T x := funext fun Z => by
      have key : (Function.update (Function.update (x + z) (.theta i j) Z.toCols₁) (.ex i j) Z.toCols₂ᵀ : G.Args) =
          Function.update (Function.update x (.theta i j) Z.toCols₁) (.ex i j) Z.toCols₂ᵀ +
            Function.update (Function.update z (.theta i j) 0) (.ex i j) 0 := by
        funext b
        by_cases hb : b = .ex i j
        · subst hb; simp
        · by_cases hb' : b = .theta i j
          · subst hb'; simp [Function.update_of_ne hne]
          · simp [Function.update_of_ne hb, Function.update_of_ne hb']
      refine (congrArg T key).trans (hT.2.2 _ _ fun b => ?_)
      by_cases hb : b = .ex i j
      · subst hb; simp
      · by_cases hb' : b = .theta i j
        · subst hb'; simp [Function.update_of_ne hne]
        · simpa [Function.update_of_ne hb, Function.update_of_ne hb'] using hz b
    have e2 : G.joinA i j (x + z) = G.joinA i j x + G.joinA i j z := by
      ext r (s | s) <;> simp [Grid.joinA]
    have hj : G.joinA i j z ∈ matLat (Fin (G.rank (i + 1, j + 1))) (ϖ ^ e • SplitFlip.stdLat k (G.Cols i j)) := by
      rw [FourierDepth.mem_matLat_smul_stdLat]
      have h3 := FourierDepth.mem_matLat_smul_stdLat.1 (hz (.ex i (j + 1)))
      have h4 := FourierDepth.mem_matLat_smul_stdLat.1 (hz (.theta (i + 1) j))
      rintro r (s | s)
      · simpa [Grid.joinA] using h3 r s
      · simpa [Grid.joinA] using h4 s r
    rw [hfl, hfl, e1, e2, (hN x).2 _ _ hj]
end Flip2
end GlobalTheory.FunObj
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
end GlobalTheory.SplitFlip
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
section Flip2
open scoped Pointwise
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k] {G : Grid k}
theorem isTensor_flips {ψ : AddChar k Circle} {ϖ : kˣ} {e : ℕ} (hϖ : IsUnif ϖ) (hψ : HasConductor ψ 1) (he : 1 ≤ e) :
    ∀ (l : List (ℕ × ℕ)) (S : G.PiLocalization₂), (∀ x ∈ l, CondLE ϖ e (G.nu x.1 x.2)) → CanFlip S.path l →
      (∀ X, IsOpen (S.level X : Set (GL (Fin (G.rank X)) k)) ∧ S.level X ≤ KO k _) → G.IsTensor ϖ e S.path S.tensor →
      G.IsTensor ϖ e (S.flips .one ψ ϖ e l).path (S.flips .one ψ ϖ e l).tensor := by
  intro l
  induction l with
  | nil => intro S _ _ _ hT; exact hT
  | cons x l ih =>
    intro S hν hc hJ hT
    obtain _ | ⟨hp, hc'⟩ := hc
    have hsub := hp.subset
    refine ih (S.flip .one ψ ϖ e x) (fun y hy => hν y (List.mem_cons_of_mem _ hy)) hc' (fun X => ?_) ?_
    · change IsOpen (G.flipLevel x.1 x.2 S.level X : Set (GL (Fin (G.rank X)) k)) ∧ G.flipLevel x.1 x.2 S.level X ≤ _
      by_cases hX : X = (x.1 + 1, x.2 + 1)
      · subst hX; simp only [Grid.flipLevel, Function.update_self]; exact ⟨isOpen_KO, le_rfl⟩
      · simp only [Grid.flipLevel, Function.update_of_ne hX]; exact hJ X
    · exact isTensor_flipTensor hϖ hψ he (hν x List.mem_cons_self) (hJ _).1 (hJ _).2 (hsub (by simp))
        (hsub (by simp)) hT
end Flip2
end GlobalTheory.FunObj
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
theorem isTensor_Tflip {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T} (hL : L.Is μ₀) {G : GridData L sc}
    (W : G.Weil) (B : Frames G) (t : T) (Φ : G.Datum) (hde : Nat.Coprime D.host.pde (D.host.QS * D.host.q) ∧ Nat.Coprime D.host.pde' (D.host.QS * D.host.q))
    (hc : ∀ P ∈ L.Q t, ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal) {w : Pl D.host.E} (hw : w ∈ locPl G t) :
    (locGrid G t w).IsTensor (unifAt w) (depthAt G w) (oppositePath D.R.m) (Tflip W B t Φ w) := by
  have hg := (Good.locGrid_isGood hL G W t hde hc).1 w hw
  have hadm := GivenAdm.givenStage_isAdmissible hL B t Φ hw
  have hm : 0 < D.R.m := by have := D.R.two_le_m; omega
  have h00 := hg.square 0 hm 0 hm
  have hν : ∀ x ∈ flipOrder D.R.m, CondLE (unifAt w) (depthAt G w) ((locGrid G t w).nu x.1 x.2) := by
    intro x hx
    simp only [flipOrder, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, j, hj, rfl⟩ := hx
    rw [← Grid.alpha_div_beta]
    exact (hg.square i hi j hj).condν
  rw [← (flipStage_path_level t w B W Φ).1]
  exact isTensor_flips h00.unif h00.cond h00.one_le (flipOrder D.R.m) (givenStage t w B Φ) hν (canFlip_flipOrder _).1
    (fun X => GivenAdm.givenLevel_open hL hw X) hadm.tensor
end GlobalTheory.FunObj
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
end GlobalTheory.FunObj
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SumSize GlobalTheory.SumCount
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
namespace GlobalTheory.CosCount
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
theorem cosFam_apply_eq_of_mem_supp {μ₀ : T} (hL : L.Is μ₀) (S : GridChoice W U) (t : T) (Φ : G.Datum)
    (hde : Nat.Coprime D.host.pde (D.host.QS * D.host.q) ∧ Nat.Coprime D.host.pde' (D.host.QS * D.host.q))
    (hc : ∀ P ∈ L.Q t, ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal) {P : Pl D.host.E} (hP : P ∈ G.pl.W0)
    (hl : P ∈ locPl G t) {β β' : CosFam G t} (hβ : β ∈ S.supp t Φ) (hβ' : β' ∈ S.supp t Φ) :
    β ⟨P, hl⟩ = β' ⟨P, hl⟩ := by
  classical
  have hs : 1 ≤ (locGrid G t P).s := one_le_sLen
  have hkeep : keepAt G P = false := by simp [keepAt, hP]
  have hdep : depthAt G P = cosExp G P := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨h1, h2⟩ := depthAt_w G hv
    rw [h1, h2]
  have hm : 0 < D.R.m := by have := D.R.two_le_m; omega
  have h00 := ((Good.locGrid_isGood hL G W t hde hc).1 P hl).square 0 hm 0 hm
  haveI := (isUnitVol_unitVol P).1
  have hT := isTensor_Tflip hL W S.B t Φ hde hc hl
  rw [hdep] at hT
  have hO := oneCoset hs (psiAt W P) (unitVol P) (givenLevel G t P) (Tflip W S.B t Φ P) (unifAt P) (cosExp G P) D.R.m_even
    (isUnif_unifAt P) h00.cond hT (fun j hj _ => ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal.givenLevel_KO G t P hj)
  have hk : keepAt G (⟨P, hl⟩ : locPl G t).1 = false := hkeep
  have hb := hβ ⟨P, hl⟩
  have hb2 := hβ' ⟨P, hl⟩
  rw [hk] at hb hb2
  exact funext fun i => (hO _ hb i).trans (hO _ hb2 i).symm
end GlobalTheory.CosCount
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SumSize GlobalTheory.SumCount
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
namespace GlobalTheory.CosCount
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
theorem supp_subsingleton {μ₀ : T} (hL : L.Is μ₀) (S : GridChoice W U) (t : T) (Φ : G.Datum)
    (hde : Nat.Coprime D.host.pde (D.host.QS * D.host.q) ∧ Nat.Coprime D.host.pde' (D.host.QS * D.host.q)) (hQ : L.Q t = ∅) : (S.supp t Φ).Subsingleton := by
  classical
  intro β hβ β' hβ'
  have hc : ∀ P ∈ L.Q t, ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := by
    intro P hP; rw [hQ] at hP; exact absurd hP (Finset.notMem_empty _)
  funext ⟨P, hl⟩
  have hP : P ∈ G.pl.W0 := by
    rcases Finset.mem_union.1 hl with h | h
    · exact h
    · rw [hQ] at h; exact absurd h (Finset.notMem_empty _)
  exact cosFam_apply_eq_of_mem_supp hL S t Φ hde hc hP hl hβ hβ'
end GlobalTheory.CosCount
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SumSize GlobalTheory.SumCount
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
namespace GlobalTheory.CosCount
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
theorem cosK : GlobalTheory.FunPr.Hypotheses₂ → CosK := by
  intro _
  refine ⟨0, fun CF _ => ⟨0, fun ε C hC => ⟨0, fun D large₂ _ _ Γ _ _ Pl0 T A Ks _ _ _ R F s ch _ _ _ => ?_⟩⟩⟩
  intro Φ
  have hL := s.core.lev
  have hde := GlobalTheory.RowClaim.Test.pde_ne_q s
  have hQ := GlobalTheory.LiftLower.Q_base hL
  have hsub : (ch.S.supp A.μ0 Φ).Subsingleton := supp_subsingleton hL ch.S.toGridChoice A.μ0 Φ hde hQ
  have h1 : ((ch.S.supp A.μ0 Φ).ncard : ℝ) ≤ 1 := by
    haveI : Finite (ch.S.supp A.μ0 Φ) := hsub.finite.to_subtype
    exact_mod_cast Set.ncard_le_one_iff_subsingleton.mpr hsub
  have hb : 1 ≤ large₂.sc.b := Real.one_le_exp (Real.rpow_nonneg (by linarith [large₂.sc.one_lt_alt]) _)
  have hX := ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal.sig_nonneg ch.G
  have hlog : 0 ≤ Real.log large₂.sc.b := Real.log_nonneg hb
  have ha : 0 ≤ (D.R.m : ℝ) * aOne ch.G C large₂.sc.b := by
    unfold aOne
    have : (0 : ℝ) ≤ C := hC
    positivity
  exact h1.trans (Real.one_le_exp ha)
end GlobalTheory.CosCount
end
end
section
open GlobalTheory.SumCount GlobalTheory.SumSize
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.cosine_count_of_hypotheses : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.SumCount.CosK := by
  first | exact @GlobalTheory.CosCount.cosK | exact GlobalTheory.CosCount.cosK | (intros; apply GlobalTheory.CosCount.cosK <;> assumption)
end
section
open GlobalTheory.SumSize GlobalTheory.RowClaim
namespace GlobalTheory.SumCount
theorem infCountK : GlobalTheory.FunPr.Hypotheses₂ → DepthK → InfCountK := fun hP hD =>
  infCountK_of GlobalTheory.T.datumCountBound_largeData (GlobalTheory.T.cosine_count_of_hypotheses hP) (GlobalTheory.T.pureTensorCountBound_of_cosetDepthBound hD)
end GlobalTheory.SumCount
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.FunPr.Hypotheses₂ → DepthK → InfCountK := by
  first | exact @GlobalTheory.SumCount.infCountK | exact GlobalTheory.SumCount.infCountK | (intros; apply GlobalTheory.SumCount.infCountK <;> assumption)
