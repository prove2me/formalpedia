-- Prove2me | solution 1 for Helfgott.integral_majorArcs_le_book_v4
-- status  : ACCEPTED   (prove)
-- author  : @Barry Zhou
-- created : 2026-12-12T22:07:39.254085+00:00
-- url     : https://prove2.me/submissions/9535ffa0-6c06-410f-8c0a-895355756e55

-- OpenAI Codex for Barry Zhou. Major arcs with all integer lifts.
import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook

namespace CoverPeriod
open MeasureTheory Set
open scoped ENNReal

/-- Projecting a measurable set onto one period can merge different translates.
Count each translate separately for an upper bound, then unfold the period. -/
theorem per (f : ℝ → ℝ≥0∞) (hp : ∀ x : ℝ, ∀ k : ℤ, f (x + (k:ℝ)) = f x)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ x in Set.Ioc (0:ℝ) 1 ∩ (⋃ k : ℤ, {x : ℝ | x + (k:ℝ) ∈ s}), f x) ≤
      ∫⁻ y in s, f y := by
  let T (k : ℤ) := Set.Ioc (k:ℝ) ((k:ℝ)+1) ∩ s
  have hm (k : ℤ) : MeasurableSet (T k) := measurableSet_Ioc.inter hs
  have hd : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    have aux (i j : ℤ) (h : i < j) : Disjoint (T i) (T j) := by
      have hle : (i:ℝ) + 1 ≤ (j:ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
      exact (Ioc_disjoint_Ioc_of_le hle).mono inter_subset_left inter_subset_left
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact aux i j h
    · exact (aux j i h).symm
  have ht (k : ℤ) :
      (∫⁻ x in Set.Ioc (0:ℝ) 1 ∩ {x : ℝ | x + (k:ℝ) ∈ s}, f x) =
        ∫⁻ y in T k, f y := by
    have he : (· + (k:ℝ)) ⁻¹' T k = Set.Ioc (0:ℝ) 1 ∩ {x : ℝ | x + (k:ℝ) ∈ s} := by
      ext x
      simp only [T, mem_preimage, mem_inter_iff, mem_Ioc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h₁,h₂⟩,h⟩
        exact ⟨⟨by linarith,by linarith⟩,h⟩
      · rintro ⟨⟨h₁,h₂⟩,h⟩
        exact ⟨⟨by linarith,by linarith⟩,h⟩
    have h := (measurePreserving_add_right (volume : Measure ℝ) (k:ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight (k:ℝ)).measurableEmbedding f (T k)
    simpa only [he, hp] using h
  rw [Set.inter_iUnion]
  refine (lintegral_iUnion_le _ _).trans ?_
  simp_rw [ht]
  rw [← lintegral_iUnion hm hd]
  exact lintegral_mono_set (iUnion_subset fun _ => inter_subset_right)

end CoverPeriod

open MeasureTheory Set
open scoped ENNReal Classical

namespace CoverArcs
open Helfgott

private def lifted (x : ℝ) (q b : ℕ) : Set ℝ :=
  Ioc 0 1 ∩ ⋃ k : ℤ, {t : ℝ | t + (k:ℝ) ∈ arc 8 150000 x q b}

private lemma reduce {x t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (q : ℕ) (hq : q ∈ Qset 150000)
    (a : ℤ) (ha : IsCoprime a (q : ℤ))
    (hy : t ∈ Ioo (a/q - wrad 8 150000 x q) (a/q + wrad 8 150000 x q)) :
    ∃ b ∈ Bset q, t ∈ lifted x q b := by
  have hq0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hqz : 0 < (q:ℤ) := by exact_mod_cast hq0
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq0
  let b := (a % (q:ℤ)).toNat
  let k := a / (q:ℤ)
  have hb : (b:ℤ) = a % (q:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hqz.ne')
  have hbk : (b:ℤ) + q*k = a := by rw [hb]; exact Int.emod_add_mul_ediv _ _
  have hbq : b < q := by
    have h := Int.emod_lt_of_pos a hqz
    omega
  have hcop : b.Coprime q := Nat.isCoprime_iff_coprime.mp
    (IsCoprime.of_add_mul_left_left (z:=k) (by rw [hbk]; exact ha))
  refine ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbq,hcop⟩,
    ht,mem_iUnion.mpr ⟨-k,?_⟩⟩
  have he : (b:ℝ) + q*k = a := by exact_mod_cast hbk
  have ht' : (a:ℝ) / q = b / (q:ℝ) + k := by
    rw [← he,add_div,mul_div_cancel_left₀ _ hqr.ne']
  change t + ((-k:ℤ):ℝ) ∈ Ioo _ _
  rw [Int.cast_neg,mem_Ioo]
  rw [mem_Ioo,ht'] at hy
  constructor <;> linarith only [hy.1,hy.2]

lemma cover (x : ℝ) :
    Ioc (0:ℝ) 1 ∩ TernaryGoldbach.Helfgott.majorArcs 8 150000 x ⊆
      ⋃ q ∈ Qset 150000, ⋃ b ∈ Bset q, lifted x q b := by
  rintro t ⟨ht,hy⟩
  simp only [TernaryGoldbach.Helfgott.majorArcs,mem_union,mem_iUnion] at hy
  simp only [mem_iUnion,exists_prop]
  rcases hy with ⟨q,⟨hp,hu,ho⟩,a,ha,hy⟩ | ⟨q,⟨hp,hu,he⟩,a,ha,hy⟩
  · have hqt : qt q = 2 * q := if_neg (Nat.not_even_iff_odd.mpr ho)
    have hq : q ∈ Qset 150000 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp,Nat.le_floor (by linarith)⟩,?_⟩
      rw [hqt,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [hu]
    refine ⟨q,hq,reduce ht q hq a ha ?_⟩
    rwa [wrad,hqt,Nat.cast_mul,Nat.cast_ofNat]
  · have hqt : qt q = q := if_pos he
    have hq : q ∈ Qset 150000 :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp,Nat.le_floor hu⟩,by rwa [hqt]⟩
    refine ⟨q,hq,reduce ht q hq a ha ?_⟩
    rwa [wrad,hqt]

private lemma union_bound (f : ℝ → ℝ≥0∞) (s : Finset ℕ) (A : ℕ → Set ℝ) :
    (∫⁻ y in ⋃ i ∈ s, A i, f y) ≤ ∑ i ∈ s, ∫⁻ y in A i, f y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hU : (⋃ j ∈ insert i s, A j) = A i ∪ ⋃ j ∈ s, A j := by
      ext y
      simp only [mem_iUnion,exists_prop,Finset.mem_insert,mem_union]
      aesop
    rw [Finset.sum_insert hi,hU]
    exact (lintegral_union_le f _ _).trans (add_le_add le_rfl ih)

private lemma periodic (x y : ℝ) (k : ℤ) :
    TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x (y+k) =
    TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x y := by
  unfold TernaryGoldbach.Helfgott.S
  refine tsum_congr fun n => ?_
  have he : TernaryGoldbach.e ((n:ℝ)*k) = 1 := by
    unfold TernaryGoldbach.e
    rw [← Complex.exp_int_mul_two_pi_mul_I ((n:ℤ)*k)]
    push_cast
    ring_nf
  rw [mul_add,TernaryGoldbach.e_add,he,mul_one]

end CoverArcs

open CoverArcs Helfgott

theorem solution {x : ℝ} (hx : 0 < x) :
    (∫ alpha in Set.Ioc (0 : ℝ) 1 ∩ TernaryGoldbach.Helfgott.majorArcs 8 150000 x, ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x alpha‖ ^ 2) ≤
      ∑ q ∈ Qset 150000, ∑ b ∈ Bset q,
        ∫ y in arc 8 150000 x q b, ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x y‖ ^ 2 := by
  let F := fun t => ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x t‖ ^ 2
  let f := fun t => ENNReal.ofReal (F t)
  have hF : Continuous F :=
    (TernaryGoldbach.continuous_expTsum (TernaryGoldbach.Helfgott.summable_etaPlus hx)).norm.pow 2
  have h0 (y : ℝ) : 0 ≤ F y := sq_nonneg _
  have hI (s : Set ℝ) : 0 ≤ ∫ y in s, F y := integral_nonneg h0
  let M := Set.Ioc (0 : ℝ) 1 ∩ TernaryGoldbach.Helfgott.majorArcs 8 150000 x
  have hM : IntegrableOn F M := hF.integrableOn_Icc.mono_set
    (inter_subset_left.trans Ioc_subset_Icc_self)
  have harc (q b : ℕ) : IntegrableOn F (arc 8 150000 x q b) :=
    hF.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hp (y : ℝ) (k : ℤ) : f (y+k) = f y := by simp only [f,F,CoverArcs.periodic]
  change (∫ y in M, F y) ≤ ∑ q ∈ Qset 150000, ∑ b ∈ Bset q, ∫ y in arc 8 150000 x q b, F y
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hI _)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hM (Filter.Eventually.of_forall h0),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hI _)]
  refine le_trans (lintegral_mono_set (cover x)) ?_
  refine (CoverArcs.union_bound f _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hI _)]
  refine (CoverArcs.union_bound f _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [ofReal_integral_eq_lintegral_ofReal (harc q b) (Filter.Eventually.of_forall h0)]
  exact CoverPeriod.per f hp (arc 8 150000 x q b) measurableSet_Ioo
