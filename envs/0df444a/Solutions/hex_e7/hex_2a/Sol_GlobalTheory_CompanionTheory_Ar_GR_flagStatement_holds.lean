-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.flagStatement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:47:03.392804+00:00
-- url     : https://prove2.me/submissions/3bd1a1dc-4737-4d35-9936-5e3c30d914c3

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_90.hex_25.Def_ReciprocityTheory_DualLattices_ProdDvdOfIso
import Definitions.hex_47.hex_76.Def_ReciprocityTheory_DualLattices_InvolutionPermApplyZero
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_HasColenNotUniqueWithoutGuard
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_45.hex_10.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupGenerationStatement
import Definitions.hex_77.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalLengthsStatement
import Definitions.hex_84.hex_83.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderBasisIdealsStatement
import Definitions.hex_91.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderBasisLengthsStatement
import Definitions.hex_be.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGeneratesStatement
import Definitions.hex_53.hex_91.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderBasisColengthStatement
import Definitions.hex_18.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProductInequalitiesForceEqualityStatement
import Definitions.hex_83.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalIdealStatement
import Definitions.hex_28.hex_88.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusValuationStatement
import Definitions.hex_a2.hex_45.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NonFundamentalEigenLeSquareAugmentationStatement
import Definitions.hex_1e.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusProductStatement
import Definitions.hex_a3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigenStatement
import Definitions.hex_b6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupTranslationStatement
import Definitions.hex_52.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagComparisonTheorem
import Theorems.hex_d9.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_GR_FlagClose_v_le_of_span_le
import Theorems.hex_44.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_GR_FlagClose_v_eq_of_span_eq
import Theorems.hex_21.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_GR_FlagClose_span_eq_of_le_of_v_eq
import Theorems.hex_ae.hex_27.Thm_P2M_GlobalTheory_CompanionTheory_Ar_GR_FlagClose_hasLen_le_one__8948ea5de6d9
import Theorems.hex_d6.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_GR_FlagClose_prod_fin_shift
import Theorems.hex_3b.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_GR_FlagClose_pow_period
import Theorems.hex_b3.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_GR_FlagClose_pow_mod
import Theorems.hex_f1.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_GR_FlagClose_prod_chars
import Theorems.hex_b2.hex_f9.Thm_GlobalTheory_CompanionTheory_Relay_fundamental_ideal_frobenius_product
import Theorems.hex_4f.hex_11.Thm_GlobalTheory_CompanionTheory_Relay_fundamental_ideal_frobenius_valuation
import Theorems.hex_b9.hex_99.Thm_GlobalTheory_CompanionTheory_Relay_non_fundamental_eigen_le_square_augmentation
import Theorems.hex_b0.hex_2c.Thm_GlobalTheory_CompanionTheory_Relay_stable_hopf_order_basis_colength
import Theorems.hex_bc.hex_f3.Thm_GlobalTheory_CompanionTheory_Relay_stable_hopf_order_basis_lengths
import Theorems.hex_1d.hex_24.Thm_GlobalTheory_CompanionTheory_Relay_stable_hopf_order_fundamental_ideal
import Theorems.hex_10.hex_e4.Thm_GlobalTheory_CompanionTheory_Relay_stable_hopf_order_fundamental_lengths
import Theorems.hex_34.hex_14.Thm_GlobalTheory_HopfOrderCheck_hasColen_unique
import Theorems.hex_da.hex_0f.Thm_GlobalTheory_T_character_ideal_principal_eigen
import Theorems.hex_3b.hex_68.Thm_GlobalTheory_T_fundamental_ideal_frobenius_product
import Theorems.hex_5d.hex_05.Thm_GlobalTheory_T_fundamental_ideal_frobenius_valuation
import Theorems.hex_3a.hex_93.Thm_GlobalTheory_T_non_fundamental_eigen_le_square_augmentation
import Theorems.hex_8b.hex_36.Thm_GlobalTheory_T_product_inequalities_force_equality
import Theorems.hex_78.hex_97.Thm_GlobalTheory_T_stable_hopf_order_basis_colength
import Theorems.hex_2b.hex_20.Thm_GlobalTheory_T_stable_hopf_order_basis_ideals
import Theorems.hex_33.hex_18.Thm_GlobalTheory_T_stable_hopf_order_basis_lengths
import Theorems.hex_8f.hex_02.Thm_GlobalTheory_T_stable_hopf_order_fundamental_ideal
import Theorems.hex_0f.hex_ad.Thm_GlobalTheory_T_stable_hopf_order_fundamental_lengths
import Theorems.hex_40.hex_98.Thm_GlobalTheory_T_stable_hopf_order_subgroup_generation
import Theorems.hex_01.hex_4b.Thm_GlobalTheory_T_stable_hopf_order_subgroup_translation
import Theorems.hex_be.hex_9f.Thm_GlobalTheory_T_teichmuller_character_order_generates
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
import Theorems.hex_d3.hex_4d.Thm_ReciprocityTheory_PGsh_Up_hasColen_of_lat
import Theorems.hex_eb.hex_2e.Thm_ReciprocityTheory_PGsh_Up_hasLen_subsingleton
import Theorems.hex_ce.hex_24.Thm_ReciprocityTheory_PGsh_Up_hasLen_unique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR
open FlagClose
namespace GlobalTheory.CompanionTheory.Ar.GR
theorem _root_.solution : FlagStatement := by
  intro p _ C _ _ _ v R _ _ hv hp F _ _ _ _ N _ _ _ _ AA hFS hT n b hG σ hσ
  obtain ⟨f, hf0, hf⟩ : ∃ f : ℕ, 0 < f ∧ Fintype.card F = p ^ f := by
    obtain ⟨k, -, e⟩ := FiniteField.card F p
    exact ⟨k, k.pos, e⟩
  have hpp : p.Prime := Fact.out
  obtain ⟨hord, -, hfp, hfund, -⟩ := GlobalTheory.T.teichmuller_character_order_generates p C v R hv hp F f hf σ hσ
  have hFp : ∀ s, IsFund p (σ ^ p ^ s) := hfp
  have hbK : ∀ i : Fin n, b i ∉ flagSub b i := fun i =>
    b.linearIndependent.notMem_span_image (by simp)
  have hstep := fun i : Fin n =>
    GlobalTheory.T.stable_hopf_order_subgroup_translation p C v R hv hp F f hf N AA hFS (flagSub b i) (b i) (hbK i)
  choose S hSc hSF using fun i => (hstep i).1
  have hres : ∀ i : Fin n, stepOrder AA.carrier (flagSub b i) (b i) =
      stepOrderRes AA.carrier (flagSub b i) (b i) := fun i => (hstep i).2
  choose c hc0 hcX using fun (i : Fin n) (s : ℕ) =>
    (GlobalTheory.T.character_ideal_principal_eigen p C v R hv hp F f hf (S i) (hSF i) (σ ^ p ^ s)).1
  have hom := fun i : Fin n =>
    GlobalTheory.T.fundamental_ideal_frobenius_product p C v R hv hp F f hf (S i) (hSF i) σ hσ (c i) (hcX i)
  choose δ hδ using fun (i : Fin n) (s : ℕ) => (hom i s).2.1
  have hδL : ∀ (i : Fin n) (s : ℕ), HasLen v R (OmType (S i).carrier (σ ^ p ^ (s + 1)))
      (v (algebraMap R C (δ i s))) := fun i s => (hom i s).2.2 _ (hδ i s)
  have hstepL : ∀ (i : Fin n) (s : ℕ),
      HasLen v R (OmType (stepOrder AA.carrier (flagSub b i) (b i)) (σ ^ p ^ (s + 1)))
        (v (algebraMap R C (δ i s))) := by
    intro i s
    rw [← hSc i]
    exact hδL i s
  have hXc : ∀ (i : Fin n) (s : ℕ),
      idealX AA.carrier (flagSub b i) (b i) (σ ^ p ^ s) = Ideal.span {c i s} := by
    intro i s
    show xIdeal (stepOrder AA.carrier (flagSub b i) (b i)) (σ ^ p ^ s) = _
    rw [← hSc i]
    exact hcX i s
  obtain ⟨d, hdD, hdL⟩ := GlobalTheory.T.stable_hopf_order_fundamental_lengths p C v R hv hp F f hf N AA hFS σ hσ n b
  obtain ⟨cA, cN, cO, hcA, hcN, hcO, e1, e2⟩ := hT
  obtain ⟨hLex, hLprod⟩ := GlobalTheory.T.stable_hopf_order_fundamental_ideal p C v R hv hp F f hf N AA hFS σ hσ
  choose L hL0 hL using hLex

  have hnf : ∀ χ : MulChar F R, ¬ IsFund p χ → L χ = 1 := by
    intro χ hχ
    have hsub : ∀ i : Fin n,
        HasLen v R (OmType (stepOrder AA.carrier (flagSub b i) (b i)) χ) 1 := by
      intro i
      rw [← hSc i]
      have hle := GlobalTheory.T.non_fundamental_eigen_le_square_augmentation p C v R hv hp F f hf (S i) (hSF i) χ hχ
      haveI : Subsingleton (OmType (S i).carrier χ) := by
        refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 ?_)
        intro x _
        exact hle x.2
      exact hasLen_subsingleton v R _
    have h1 := GlobalTheory.T.stable_hopf_order_basis_lengths p C v R hv hp F f hf N AA hFS n b χ (fun _ => 1) (L χ) hsub (hL χ)
    exact le_antisymm (hasLen_le_one' hv (hL χ)) (by simpa using h1)

  have hcN0 : cN ≠ 0 := by
    obtain ⟨B, hB, h⟩ := AA.lat
    have e := GlobalTheory.HopfOrderCheck.hasColen_unique v (fun r => hv.map_le_one r) hcN ⟨B, h, rfl⟩
    rw [e]
    exact (Valuation.ne_zero_iff v).2 hB.ne_zero

  have hvc0 : ∀ (i : Fin n) (s : ℕ), v (algebraMap R C (c i s)) ≠ 0 := fun i s =>
    (Valuation.ne_zero_iff v).2 fun e => hc0 i s (hv.hom_inj (by simpa using e))
  have hcmod : ∀ (i : Fin n) (s : ℕ), Ideal.span {c i (s % f)} = Ideal.span {c i s} := by
    intro i s
    rw [← hXc, ← hXc, pow_mod hf]
  have hvper : ∀ (i : Fin n), v (algebraMap R C (c i f)) = v (algebraMap R C (c i 0)) := by
    intro i
    have h := hcmod i f
    rw [Nat.mod_self] at h
    exact (v_eq_of_span_eq hv h).symm
  have hxD : ∀ (t : Fin n) (s : Fin f),
      v (algebraMap R C (c t s)) ≤ v (algebraMap R C (d t s)) := by
    intro t s
    have h := GlobalTheory.T.stable_hopf_order_subgroup_generation p C v R hv hp F f hf N AA hFS (flagSub b t) (b t) (hbK t) (hG t)
      (σ ^ p ^ (s : ℕ)) (hFp s)
    rw [hXc, hdD] at h
    exact v_le_of_span_le hv h
  have hDA : ∏ t, ∏ s, v (algebraMap R C (d t s)) = cA := hasLen_unique hv hdL hcA

  choose cs hcs using fun i : Fin n => hasColen_of_lat v (S i).lat
  have hcsq : ∀ i : Fin n, cs i ^ 2 =
      (∏ s : Fin f, v (algebraMap R C (c i s))) ^ (p ^ f * (p - 1)) := fun i =>
    (GlobalTheory.T.fundamental_ideal_frobenius_valuation p C v R hv hp F f hf (S i) (hSF i) σ hσ (c i) (hcX i)).2 _ (hcs i)
  have hcfl : cN ^ (p ^ f) = (∏ i, cs i) ^ Fintype.card N :=
    GlobalTheory.T.stable_hopf_order_basis_ideals p C v R hv hp F f hf N AA hFS n b cs cN
      (fun i => by rw [← hSc i]; exact hcs i) hcN
  have hxN : (∏ t, ∏ s : Fin f, v (algebraMap R C (c t s))) ^ (Fintype.card N * (p - 1)) =
      cN ^ 2 := by
    have hq : p ^ f ≠ 0 := pow_ne_zero _ hpp.ne_zero
    refine (pow_left_inj₀ zero_le' zero_le' hq).1 ?_
    calc ((∏ t, ∏ s : Fin f, v (algebraMap R C (c t s))) ^ (Fintype.card N * (p - 1))) ^ p ^ f
        = (∏ t, (∏ s : Fin f, v (algebraMap R C (c t s))) ^ (p ^ f * (p - 1))) ^ Fintype.card N := by
          rw [Finset.prod_pow, ← pow_mul, ← pow_mul]
          congr 1
          ring
      _ = (∏ t, cs t ^ 2) ^ Fintype.card N := by simp only [hcsq]
      _ = (cN ^ 2) ^ p ^ f := by
          rw [Finset.prod_pow, ← pow_mul, pow_right_comm cN, hcfl, ← pow_mul, mul_comm 2]

  have hdx : ∏ t, ∏ s : Fin f, v (algebraMap R C (δ t s)) =
      (∏ t, ∏ s : Fin f, v (algebraMap R C (c t s))) ^ (p - 1) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hP : ∏ s : Fin f, v (algebraMap R C (c t s)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun s _ => hvc0 t s
    have hsh := prod_fin_shift f (fun s => v (algebraMap R C (c t s))) (hvper t) (hvc0 t 0)
    have hmul : (∏ s : Fin f, v (algebraMap R C (c t s))) ^ p =
        (∏ s : Fin f, v (algebraMap R C (δ t s))) *
          ∏ s : Fin f, v (algebraMap R C (c t s)) := by
      rw [← Finset.prod_pow]
      conv_rhs => rw [← hsh]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [← map_pow, ← map_pow, hδ, map_mul, map_mul]
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hpp.one_le).symm
    have h2 : (∏ s : Fin f, v (algebraMap R C (c t s))) ^ (p - 1) *
        ∏ s : Fin f, v (algebraMap R C (c t s)) =
        (∏ s : Fin f, v (algebraMap R C (c t s))) ^ p := by
      rw [← pow_succ, ← hp1]
    exact (mul_right_cancel₀ hP (h2.trans hmul)).symm
  have hrle : ∀ s : Fin f, ∏ t, v (algebraMap R C (δ t s)) ≤ L (σ ^ p ^ ((s : ℕ) + 1)) :=
    fun s => GlobalTheory.T.stable_hopf_order_basis_lengths p C v R hv hp F f hf N AA hFS n b (σ ^ p ^ ((s : ℕ) + 1))
      (fun i => v (algebraMap R C (δ i s))) _ (fun i => hstepL i s) (hL _)
  have hrO : ∏ s : Fin f, L (σ ^ p ^ ((s : ℕ) + 1)) = cO := by
    have h1 := prod_fin_shift f (fun s => L (σ ^ p ^ s))
      (by simpa using congrArg L (pow_period hf σ 0)) (hL0 _)
    have h2 := prod_chars hpp hf0 σ hord (fun m hm => hfund _ hm) L hnf
    have h3 := hasLen_unique hv (hLprod (fun m => L (σ ^ m)) (fun m _ => hL _)) hcO
    exact h1.trans (h2.symm.trans h3)
  obtain ⟨hDx, hlen⟩ := GlobalTheory.T.product_inequalities_force_equality (Fin n) (Fin f) (Fintype.card N) (p - 1) Fintype.card_pos
    (Nat.sub_pos_of_lt hpp.one_lt)
    (fun t s => v (algebraMap R C (c t s))) (fun t s => v (algebraMap R C (d t s)))
    (fun t s => v (algebraMap R C (δ t s))) (fun s => L (σ ^ p ^ ((s : ℕ) + 1))) cA cN cO hcN0
    hxD hDA hxN e1 hrle hrO hdx e2

  have hCD : ∀ (i : Fin n) (s : Fin f), Ideal.span {c i s} = Ideal.span {d i s} := by
    intro i s
    refine span_eq_of_le_of_v_eq hv (hc0 i s) ?_ (hDx i s).symm
    have h := GlobalTheory.T.stable_hopf_order_subgroup_generation p C v R hv hp F f hf N AA hFS (flagSub b i) (b i) (hbK i) (hG i)
      (σ ^ p ^ (s : ℕ)) (hFp s)
    rwa [hXc, hdD] at h
  have hD : ∀ (i : Fin n) (s : ℕ),
      idealD p AA.carrier (flagSub b i) (b i) (σ ^ p ^ s) = Ideal.span {c i s} := by
    intro i s
    have hs : s % f < f := Nat.mod_lt _ hf0
    have h := hdD i ⟨s % f, hs⟩
    have h' := hCD i ⟨s % f, hs⟩
    simp only at h h'
    rw [pow_mod hf] at h
    rw [h, ← h', hcmod]
  have hsucc : ∀ s : ℕ, σ ^ p ^ (s % f + 1) = σ ^ p ^ (s + 1) := by
    intro s
    rw [pow_succ, pow_succ, pow_mul, pow_mul, pow_mod hf]
  have hall : ∀ s : ℕ, HasLen v R (OmType AA.carrier (σ ^ p ^ (s + 1)))
      (∏ i, v (algebraMap R C (δ i s))) := by
    intro s
    have hs : s % f < f := Nat.mod_lt _ hf0
    have h := hlen ⟨s % f, hs⟩
    simp only at h
    have hδe : ∀ i : Fin n, v (algebraMap R C (δ i s)) = v (algebraMap R C (δ i (s % f))) := by
      intro i
      have h2 := hδL i (s % f)
      rw [hsucc] at h2
      exact hasLen_unique hv (hδL i s) h2
    simp only [hδe]
    rw [h, hsucc]
    exact hL _
  refine ⟨c, δ, fun i s => ⟨hc0 i s, hXc i s, ?_, hD i s, hδ i s, hstepL i s⟩, hall, ?_⟩
  · rw [← hres i, ← hSc i]
    exact hcX i s
  · intro j s
    exact GlobalTheory.T.stable_hopf_order_basis_colength p C v R hv hp F f hf N AA hFS n b (σ ^ p ^ (s + 1))
      (fun i => v (algebraMap R C (δ i s))) (fun i => hstepL i s) (hall s) j
end GlobalTheory.CompanionTheory.Ar.GR
