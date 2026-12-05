-- Prove2me | solution 1 for GlobalTheory.T.fundamental_domain_property
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:19:56.961129+00:00
-- url     : https://prove2.me/submissions/581d6366-07b7-4b47-b151-d53c9e7c7c93

import Mathlib
import Definitions.hex_9e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainProperty
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_02.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainPropertyStatement
import Theorems.hex_d8.hex_fd.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_cf_nonneg
import Theorems.hex_ac.hex_be.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_fin_dom
import Theorems.hex_c3.hex_49.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_le_cf
import Theorems.hex_87.hex_b2.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_norm_sc_apply
import Theorems.hex_ec.hex_74.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_summable_weighted
import Theorems.hex_69.hex_75.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_term_bound
import Theorems.hex_a5.hex_a5.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_term_decay
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
section MajMain
open scoped ContDiff
theorem real_maj (E X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : X → E) (w : X → ℝ) (h : ∀ N : ℕ, ∃ C : ℝ, ∀ x, (1 + ‖P x‖) ^ N * w x ≤ C) :
    ∃ F : SchwartzMap E ℂ, (∀ u, 0 ≤ (F u).re ∧ (F u).im = 0) ∧ ∀ x, w x ≤ (F (P x)).re := by
  choose C₀ hC₀ using h
  set C : ℕ → ℝ := fun N => max (C₀ N) 0 with hCd
  have hC : ∀ N, 0 ≤ C N := fun N => le_max_right _ _
  have hw : ∀ x N, (1 + ‖P x‖) ^ N * w x ≤ C N := fun x N => (hC₀ N x).trans (le_max_left _ _)
  let φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  set b : E → ℂ := fun u => ((φ u : ℝ) : ℂ) with hbd
  have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hsupp : tsupport b ⊆ Metric.closedBall (0 : E) 2 := by
    have : tsupport b ⊆ tsupport φ := closure_mono fun x hx h0 => hx (by simp [hbd, h0])
    rwa [φ.tsupport_eq] at this
  have hbs : HasCompactSupport b :=
    (isCompact_closedBall (0 : E) 2).of_isClosed_subset (isClosed_tsupport b) hsupp
  have hA : ∀ n : ℕ, ∃ A : ℝ, ∀ x, ‖iteratedFDeriv ℝ n b x‖ ≤ A := fun n =>
    (hb.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support (hbs.iteratedFDeriv n)
  choose A hA using hA
  have hA0 : ∀ n, 0 ≤ A n := fun n => (norm_nonneg _).trans (hA n 0)
  have hs : ∀ n x, 2 < ‖x‖ → iteratedFDeriv ℝ n b x = 0 := by
    intro n x hx
    by_contra hne
    have h1 : x ∈ tsupport b := support_iteratedFDeriv_subset n hne
    have h2 := hsupp h1
    rw [mem_closedBall_zero_iff] at h2
    linarith
  set f : ℕ → E → ℂ := fun k v => (cf C k : ℂ) * b (sc E k v) with hfd
  have hf : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f k) := fun k => contDiff_const.mul (hb.comp (sc E k).contDiff)
  set v : ℕ → ℕ → ℝ := fun n k => ‖(cf C k : ℂ)‖ * A n with hvd
  have hsum : ∀ n, Summable (v n) := fun n => by
    have h0 := summable_weighted hC 0 (A n) (hA0 n)
    simp only [pow_zero, one_mul] at h0
    exact h0
  have hv : ∀ k : ℕ, (k : ℕ∞) ≤ ⊤ → Summable (v k) := fun k _ => hsum k
  have hd : ∀ (k i : ℕ) (x : E), (k : ℕ∞) ≤ ⊤ → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ v k i :=
    fun k i x _ => term_bound b hb A hA _ i k x
  let F : SchwartzMap E ℂ :=
    { toFun := fun x => ∑' k, f k x
      smooth' := contDiff_tsum hf hv hd
      decay' := fun p n => ⟨∑' k, ((2 : ℝ) ^ (k + 1)) ^ p * (‖(cf C k : ℂ)‖ * A n), fun x => by
        rw [iteratedFDeriv_tsum_apply hf hv hd (le_top) x]
        have hn : Summable fun k => ‖iteratedFDeriv ℝ n (f k) x‖ :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hd n k x le_top) (hsum n)
        calc ‖x‖ ^ p * ‖∑' k, iteratedFDeriv ℝ n (f k) x‖
            ≤ ‖x‖ ^ p * ∑' k, ‖iteratedFDeriv ℝ n (f k) x‖ := by
              gcongr
              exact norm_tsum_le_tsum_norm hn
          _ = ∑' k, ‖x‖ ^ p * ‖iteratedFDeriv ℝ n (f k) x‖ := tsum_mul_left.symm
          _ ≤ _ := (hn.mul_left _).tsum_le_tsum (fun k => term_decay b hb A hA hs _ k n p x)
              (summable_weighted hC p (A n) (hA0 n))⟩ }
  have hcf : Summable fun k => cf C k := by
    have := summable_weighted hC 0 1 zero_le_one
    simpa [Complex.norm_real, Real.norm_of_nonneg (cf_nonneg hC _), abs_of_nonneg (cf_nonneg hC _)] using this
  have hr : ∀ u, Summable fun k => cf C k * φ (sc E k u) := fun u =>
    Summable.of_nonneg_of_le (fun k => mul_nonneg (cf_nonneg hC k) φ.nonneg)
      (fun k => mul_le_of_le_one_right (cf_nonneg hC k) φ.le_one) hcf
  have hF : ∀ u, F u = ((∑' k, cf C k * φ (sc E k u) : ℝ) : ℂ) := fun u => by
    rw [Complex.ofReal_tsum]
    show ∑' k, f k u = _
    simp [hfd, hbd]
  refine ⟨F, fun u => ?_, fun x => ?_⟩
  · rw [hF, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨tsum_nonneg fun k => mul_nonneg (cf_nonneg hC k) φ.nonneg, rfl⟩
  · rw [hF, Complex.ofReal_re]
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (x := 1 + ‖P x‖) (y := (2 : ℝ))
      (by linarith [norm_nonneg (P x)]) one_lt_two
    have hk : (2 : ℝ) ^ (n + 1) ≤ 2 * (1 + ‖P x‖) := by
      rw [pow_succ]
      linarith
    have hone : φ (sc E (n + 1) (P x)) = 1 := by
      refine φ.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, norm_sc_apply, inv_mul_eq_div]
      have h2' : (0 : ℝ) < 2 ^ (n + 1) := by positivity
      rw [div_le_iff₀ h2']
      show ‖P x‖ ≤ 1 * 2 ^ (n + 1)
      linarith
    have h3 := le_cf hC (norm_nonneg (P x)) (hw x) hk
    have h4 := (hr (P x)).le_tsum (n + 1) (fun k _ => mul_nonneg (cf_nonneg hC k) φ.nonneg)
    rw [hone, mul_one] at h4
    exact h3.trans h4
end MajMain
end GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
end
end
section
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
theorem real_dom {T : Type} [Fintype T] (a b c : ℕ) (ι : Fin c → Fin b) (f : SchwartzMap (T → Fin a → Fin b → ℂ) ℂ) :
    ∃ F : SchwartzMap (T → Fin a → Fin c → ℂ) ℂ, (∀ u, 0 ≤ (F u).re ∧ (F u).im = 0) ∧
      ∀ v, ‖f v‖ ≤ (F fun τ i j => v τ i (ι j)).re := by
  refine real_maj (T → Fin a → Fin c → ℂ) (T → Fin a → Fin b → ℂ) (fun v τ i j => v τ i (ι j)) (fun v => ‖f v‖) fun N => ?_
  refine ⟨2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f, fun v => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl f v
  rw [norm_iteratedFDeriv_zero] at h
  refine le_trans ?_ h
  have hP : ‖(fun τ i j => v τ i (ι j) : T → Fin a → Fin c → ℂ)‖ ≤ ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun τ =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
          (norm_le_pi_norm (v τ i) (ι j)).trans ((norm_le_pi_norm (v τ) i).trans (norm_le_pi_norm v τ))
  gcongr
end GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
end
end
section
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
theorem pure_dom (D : D7) (θ : InfFam D) (a b c : ℕ) (ι : Fin c → Fin b)
    (f : SchwartzMap (D.what₂.Tau → Fin a → Fin b → ℂ) ℂ)
    (g : (Fin a → Fin b → Af D.host.F ⊗[D.host.F] D.host.E) → ℂ)
    (hg : g ∈ WeilM.SB (Fin a → Fin b → Af D.host.F ⊗[D.host.F] D.host.E)) :
    ∃ M ∈ schwartzA θ a c, (∀ y, 0 ≤ (M y).re ∧ (M y).im = 0) ∧
      ∀ x : Mx D a b, ‖f (fun τ i j => compAt θ τ x i j) * g (fun i j => finPart D (x i j))‖ ≤
        (M (x.submatrix id ι)).re := by
  obtain ⟨F, hF, hFd⟩ := real_dom a b c ι f
  obtain ⟨G, hG, hG0, hGd⟩ := fin_dom D a b c ι g hg
  refine ⟨fun y => F (fun τ i j => compAt θ τ y i j) * G (fun i j => finPart D (y i j)),
    Submodule.subset_span ⟨F, G, hG, rfl⟩, fun y => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2⟩ := hF (fun τ i j => compAt θ τ y i j)
    obtain ⟨h3, h4⟩ := hG0 (fun i j => finPart D (y i j))
    simp only [Complex.mul_re, Complex.mul_im, h2, h4, mul_zero, zero_mul, add_zero, sub_zero, and_true]
    exact mul_nonneg h1 h3
  · have h1 := hFd (fun τ i j => compAt θ τ x i j)
    have h2 := hGd (fun i j => finPart D (x i j))
    have e1 : (fun τ i j => (fun τ i j => compAt θ τ x i j : D.what₂.Tau → Fin a → Fin b → ℂ) τ i (ι j)) =
        (fun τ i j => compAt θ τ (x.submatrix id ι) i j) := rfl
    have e2 : (fun i j => (fun i j => finPart D (x i j) : Fin a → Fin b → _) i (ι j)) =
        (fun i j => finPart D ((x.submatrix id ι) i j)) := rfl
    rw [e1] at h1
    rw [e2] at h2
    obtain ⟨-, h4⟩ := hF (fun τ i j => compAt θ τ (x.submatrix id ι) i j)
    simp only [norm_mul, Complex.mul_re, h4, zero_mul, sub_zero]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
end GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
end
end
section
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.ColumnSplitting
theorem dom : Dom := by
  intro D θ _ a b c ι _ Φ hΦ
  induction hΦ using Submodule.span_induction with
  | mem φ h =>
    obtain ⟨f, g, hg, rfl⟩ := h
    exact DomProof.pure_dom D θ a b c ι f g hg
  | zero => exact ⟨0, zero_mem _, fun _ => by simp, fun _ => by simp⟩
  | add φ ψ _ _ h1 h2 =>
    obtain ⟨M₁, m₁, p₁, d₁⟩ := h1
    obtain ⟨M₂, m₂, p₂, d₂⟩ := h2
    refine ⟨M₁ + M₂, add_mem m₁ m₂, fun y => ?_, fun x => ?_⟩
    · simp only [Pi.add_apply, Complex.add_re, Complex.add_im, (p₁ y).2, (p₂ y).2, add_zero, and_true]
      exact add_nonneg (p₁ y).1 (p₂ y).1
    · simp only [Pi.add_apply, Complex.add_re]
      exact (norm_add_le _ _).trans (add_le_add (d₁ x) (d₂ x))
  | smul k φ _ h =>
    obtain ⟨M, m, p, d⟩ := h
    refine ⟨((‖k‖ : ℝ) : ℂ) • M, Submodule.smul_mem _ _ m, fun y => ?_, fun x => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        (p y).2, zero_mul, mul_zero, sub_zero, add_zero, and_true]
      exact mul_nonneg (norm_nonneg _) (p y).1
    · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left (d x) (norm_nonneg _)
end GlobalTheory.CompanionTheory.ColumnSplitting
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : Dom := by
  first | exact @GlobalTheory.CompanionTheory.ColumnSplitting.dom | exact GlobalTheory.CompanionTheory.ColumnSplitting.dom | (intros; apply GlobalTheory.CompanionTheory.ColumnSplitting.dom <;> assumption)
