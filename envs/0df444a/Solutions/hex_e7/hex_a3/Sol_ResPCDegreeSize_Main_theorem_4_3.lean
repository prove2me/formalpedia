-- Prove2me | solution 1 for ResPCDegreeSize.Main.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:04:46.136307+00:00
-- url     : https://prove2.me/submissions/50f2e042-33d9-46c9-84cb-e00f05f3bf92

import Mathlib
import Definitions.hex_db.hex_60.Def_ResPCDegreeSize_Main_PolynomialCalculus
import Definitions.hex_15.hex_34.Def_ResPCDegreeSize_Main_RankMaps
import Theorems.hex_7d.hex_ed.Thm_ResPCDegreeSize_Main_lemma_4_1
import Theorems.hex_25.hex_15.Thm_ResPCDegreeSize_Main_lemma_4_2
import Theorems.hex_c3.hex_c8.Thm_ResPCDegreeSize_Main_fact_2_1
import Theorems.hex_87.hex_14.Thm_ResPCDegreeSize_Main_fact_2_2
open MvPolynomial
open ResPCDegreeSize.Main

namespace ResPCDegreeSize.AuxT43

theorem derivable_mono_both {n p : ℕ} {Q Q' : Set (Poly n p)} {D E : ℕ} (hQ : Q ⊆ Q')
    (hDE : D ≤ E) {f : Poly n p} (h : PCDerivable Q D f) :
    PCDerivable Q' E f := by
  induction h with
  | ax hf hd => exact .ax (hQ hf) (hd.trans hDE)
  | zero => exact .zero
  | lin a b _ _ ih1 ih2 => exact .lin a b ih1 ih2
  | mulX i _ hd ih => exact .mulX i ih (hd.trans hDE)

theorem deg_of_mem_span {n p s d : ℕ} (g : Fin s → Poly n p) (hg : ∀ i, (g i).totalDegree ≤ d)
    {x : Poly n p} (hx : x ∈ Submodule.span (ZMod p) (Set.range g)) : x.totalDegree ≤ d := by
  have : Submodule.span (ZMod p) (Set.range g) ≤ restrictTotalDegree (Fin n) (ZMod p) d := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (mem_restrictTotalDegree _ _ _).mpr (hg i)
  exact (mem_restrictTotalDegree _ _ _).mp (this hx)

theorem deg_factor {n p d : ℕ} {x : Poly n p} (hx : x.totalDegree ≤ d) :
    (1 - x ^ (p - 1)).totalDegree ≤ (p - 1) * d := by
  refine le_trans (totalDegree_sub _ _) (max_le (by simp) ?_)
  exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ hx)

theorem rsProduct_zero {n p : ℕ} (q : Fin 0 → Poly n p) : rsProduct q = 1 := by
  simp [rsProduct]

theorem rsProduct_snoc {n p j : ℕ} (q : Fin j → Poly n p) (x : Poly n p) :
    rsProduct (Fin.snoc (α := fun _ => Poly n p) q x) = rsProduct q * (1 - x ^ (p - 1)) := by
  unfold rsProduct
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- the error-quotient map with `P = 1` factors through `V_K / C_{≤K}`. -/
theorem cRank_one_le {n p s d D K : ℕ} [Fact p.Prime] (Q : Set (Poly n p))
    (g : Fin s → Poly n p) (hg : ∀ i, (g i).totalDegree ≤ d) (hD : K + d ≤ D) :
    cRank Q D g 1 K ≤ hDim Q D K := by
  unfold cRank hDim
  set W := (CD Q D).comap (V n p K).subtype
  have hle : W ≤ LinearMap.ker (errorMap Q D g 1 K) := by
    intro f hf
    rw [LinearMap.mem_ker]
    funext i
    simp only [errorMap, mulMap, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, LinearMap.mulLeft_apply, Submodule.mkQ_apply, Pi.zero_apply]
    rw [Submodule.Quotient.mk_eq_zero]
    have hf' : (f : Poly n p) ∈ CD Q D := hf
    have hfd : (f : Poly n p).totalDegree ≤ K := (mem_restrictTotalDegree _ _ _).mp f.2
    have := (fact_2_1 Q D).2 (f : Poly n p) (1 * g i) hf' (by
      have : (1 * g i).totalDegree ≤ d := by simpa using hg i
      omega)
    rwa [mul_comm] at this
  rw [← Submodule.range_liftQ W _ hle]
  exact LinearMap.finrank_range_le _

theorem eta_nonneg_le {n p K d : ℕ} [Fact p.Prime] (hdK : d ≤ K) :
    0 ≤ eta p n K d ∧ eta p n K d ≤ 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hNpos : 0 < (Nn n K : ℝ) := by
    have : 1 ≤ Nn n K := by
      unfold Nn
      calc 1 = n.choose 0 := by simp
        _ ≤ ∑ j ∈ Finset.range (K + 1), n.choose j :=
          Finset.single_le_sum (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _) (by simp)
    exact_mod_cast this
  have hNle : (Nn n (K - d) : ℝ) ≤ Nn n K := by
    have : Nn n (K - d) ≤ Nn n K := by
      unfold Nn
      exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
    exact_mod_cast this
  have h1 : (Nn n (K - d) : ℝ) / Nn n K ≤ 1 := by rw [div_le_one hNpos]; exact hNle
  have h2 : 0 ≤ (Nn n (K - d) : ℝ) / Nn n K := by positivity
  have h3 : 0 ≤ 1 / (p : ℝ) := by positivity
  have h4 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  unfold eta
  constructor
  · apply mul_nonneg <;> linarith
  · nlinarith

theorem iter {n p s d K D t : ℕ} [Fact p.Prime] (Q : Set (Poly n p)) (hQ : boolAxioms n p ⊆ Q)
    (hdK : d ≤ K) (hKn : K ≤ n) (hD : K + d + (p - 1) * d * t ≤ D)
    (g : Fin s → Poly n p) (hg : ∀ i, (g i).totalDegree ≤ d) :
    ∀ j, j ≤ t → ∃ q : Fin j → Poly n p,
      (∀ i, q i ∈ Submodule.span (ZMod p) (Set.range g)) ∧
      (rsProduct q).totalDegree ≤ j * ((p - 1) * d) ∧
      (cRank Q D g (rsProduct q) K : ℝ) ≤ (hDim Q D K : ℝ) * (1 - eta p n K d) ^ j := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨hη0, hη1⟩ := eta_nonneg_le (n := n) (p := p) hdK
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => i.elim0, by simp [rsProduct_zero], ?_⟩
    rw [rsProduct_zero, pow_zero, mul_one]
    have : K + d ≤ D := by
      have : 0 ≤ (p - 1) * d * t := Nat.zero_le _
      omega
    exact_mod_cast cRank_one_le Q g hg this
  | succ j ih =>
    intro hj
    obtain ⟨q, hq, hdeg, hc⟩ := ih (by omega)
    obtain ⟨X, hX⟩ : ∃ X, X = (p - 1) * d := ⟨_, rfl⟩
    have hjt : j * X + X ≤ t * X := by
      have := Nat.mul_le_mul_right X hj
      rw [Nat.succ_mul] at this; exact this
    have hDt : (p - 1) * d * t = t * X := by rw [hX]; ring
    have hpd : p * d = X + d := by
      rw [hX]
      have : p = (p - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    rw [← hX] at hdeg
    have hD2 : j * X + K + p * d ≤ D := by omega
    have hD1 : j * X + K + d ≤ D := by omega
    obtain ⟨q', hq', hrank⟩ := lemma_4_2 Q hQ g hg (rsProduct q) hdeg hdK hD2
    have h41 := (lemma_4_1 Q hQ g hg (rsProduct q) hdeg hD1 hKn).2 hdK
    refine ⟨Fin.snoc (α := fun _ => Poly n p) q q', ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [Fin.snoc_last] using hq'
      · simpa [Fin.snoc_castSucc] using hq i
    · rw [rsProduct_snoc]
      refine le_trans (totalDegree_mul _ _) ?_
      have := deg_factor (p := p) (deg_of_mem_span g hg hq')
      rw [← hX] at this
      rw [← hX, Nat.succ_mul]; omega
    · rw [rsProduct_snoc]
      set c := (cRank Q D g (rsProduct q) K : ℝ)
      set c' := (cRank Q D g (rsProduct q) (K - d) : ℝ)
      set N := (Nn n (K - d) : ℝ) / (Nn n K : ℝ)
      have hη : eta p n K d = (1 - 1 / (p : ℝ)) * N := rfl
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hpp : 0 ≤ 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have step1 : (cRank Q D g (rsProduct q * (1 - q' ^ (p - 1))) K : ℝ) ≤
          (1 - eta p n K d) * c := by
        rw [hη]
        have : (1 - 1 / (p : ℝ)) * (N * c) ≤ (1 - 1 / (p : ℝ)) * c' :=
          mul_le_mul_of_nonneg_left h41 hpp
        nlinarith
      calc _ ≤ (1 - eta p n K d) * c := step1
        _ ≤ (1 - eta p n K d) * ((hDim Q D K : ℝ) * (1 - eta p n K d) ^ j) :=
          mul_le_mul_of_nonneg_left hc (by linarith)
        _ = (hDim Q D K : ℝ) * (1 - eta p n K d) ^ (j + 1) := by ring

end ResPCDegreeSize.AuxT43

open ResPCDegreeSize.AuxT43 in
theorem solution {n p t d K D S : ℕ} [Fact p.Prime]
    (Q : Set (Poly n p)) (hQ : boolAxioms n p ⊆ Q)
    (h1 : (1 : Poly n p) ∉ CD Q D) (ht : 1 ≤ t) (hdK : d ≤ K) (hKn : K ≤ n)
    (hD : K + d + (p - 1) * d * t ≤ D) (hS : 1 ≤ S)
    (m : Fin S → ℕ) (g : ∀ ν : Fin S, Fin (m ν) → Poly n p)
    (hg : ∀ ν i, (g ν i).totalDegree ≤ d) :
    ∃ q : Fin S → Fin t → Poly n p,
      (∀ ν j, q ν j ∈ Submodule.span (ZMod p) (Set.range (g ν))) ∧
      (∀ ν, (cRank Q D (g ν) (rsProduct (q ν)) K : ℝ) ≤
        (hDim Q D K : ℝ) * (1 - eta p n K d) ^ t) ∧
      ((S : ℝ) * (1 - eta p n K d) ^ t < 1 →
        ∃ f : Poly n p, f ∈ V n p K ∧ IsMultilinear f ∧ f ∉ CD Q D ∧
          ∀ ν i, f * g ν i * rsProduct (q ν) ∈ CD Q D) := by
  have hex : ∀ ν, ∃ q : Fin t → Poly n p,
      (∀ i, q i ∈ Submodule.span (ZMod p) (Set.range (g ν))) ∧
      (rsProduct q).totalDegree ≤ t * ((p - 1) * d) ∧
      (cRank Q D (g ν) (rsProduct q) K : ℝ) ≤ (hDim Q D K : ℝ) * (1 - eta p n K d) ^ t :=
    fun ν => iter Q hQ hdK hKn hD (g ν) (hg ν) t le_rfl
  choose q hq hqdeg hqc using hex
  refine ⟨q, hq, hqc, ?_⟩
  intro hSlt
  -- the joint map
  let φ : ∀ ν : Fin S, V n p K →ₗ[ZMod p] (Fin (m ν) → Poly n p ⧸ CD Q D) :=
    fun ν => errorMap Q D (g ν) (rsProduct (q ν)) K
  let Φ : V n p K →ₗ[ZMod p] (∀ ν, LinearMap.range (φ ν)) :=
    LinearMap.pi fun ν => (φ ν).rangeRestrict
  set W := (CD Q D).comap (V n p K).subtype with hW
  have hrange : (Module.finrank (ZMod p) (LinearMap.range Φ) : ℝ) < hDim Q D K := by
    have h1' : Module.finrank (ZMod p) (LinearMap.range Φ) ≤
        ∑ ν, cRank Q D (g ν) (rsProduct (q ν)) K := by
      refine le_trans (Submodule.finrank_le _) ?_
      rw [Module.finrank_pi_fintype]
      rfl
    have hpos : 0 < hDim Q D K := by
      unfold hDim
      have h1V : (1 : Poly n p) ∈ V n p K := (mem_restrictTotalDegree _ _ _).mpr (by simp)
      have hne : (Submodule.Quotient.mk (⟨1, h1V⟩ : V n p K) : V n p K ⧸ W) ≠ 0 := by
        rw [Ne, Submodule.Quotient.mk_eq_zero]
        exact h1
      have : Nontrivial (V n p K ⧸ W) := ⟨⟨_, 0, hne⟩⟩
      exact Module.finrank_pos
    have h2 : (∑ ν, (cRank Q D (g ν) (rsProduct (q ν)) K : ℝ)) ≤
        (S : ℝ) * ((hDim Q D K : ℝ) * (1 - eta p n K d) ^ t) := by
      calc _ ≤ ∑ _ν : Fin S, (hDim Q D K : ℝ) * (1 - eta p n K d) ^ t :=
            Finset.sum_le_sum fun ν _ => hqc ν
        _ = _ := by simp
    have hHpos : (0 : ℝ) < hDim Q D K := by exact_mod_cast hpos
    have h3 : (S : ℝ) * ((hDim Q D K : ℝ) * (1 - eta p n K d) ^ t) < hDim Q D K := by
      have := mul_lt_mul_of_pos_left hSlt hHpos
      nlinarith
    have h1'' : (Module.finrank (ZMod p) (LinearMap.range Φ) : ℝ) ≤
        ∑ ν, (cRank Q D (g ν) (rsProduct (q ν)) K : ℝ) := by exact_mod_cast h1'
    linarith
  have hnot : ¬ (LinearMap.ker Φ ≤ W) := by
    intro hle
    have hk := Submodule.finrank_mono hle
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hq := Submodule.finrank_quotient_add_finrank W
    have : hDim Q D K ≤ Module.finrank (ZMod p) (LinearMap.range Φ) := by
      unfold hDim; rw [← hW]; omega
    have : (hDim Q D K : ℝ) ≤ Module.finrank (ZMod p) (LinearMap.range Φ) := by
      exact_mod_cast this
    linarith
  obtain ⟨f, hfker, hfW⟩ := Set.not_subset.mp hnot
  set F : Poly n p := (f : Poly n p) with hF
  have hFdeg : F.totalDegree ≤ K := (mem_restrictTotalDegree _ _ _).mp f.2
  have hFnot : F ∉ CD Q D := hfW
  have hker : ∀ ν i, rsProduct (q ν) * g ν i * F ∈ CD Q D := by
    intro ν i
    have h0 : Φ f = 0 := hfker
    have h1 := congrFun h0 ν
    have h2 : φ ν f = 0 := by
      have := congrArg Subtype.val h1
      simpa [Φ] using this
    have h3 := congrFun h2 i
    simp only [φ, errorMap, mulMap, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, LinearMap.mulLeft_apply, Submodule.mkQ_apply, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero] at h3
    exact h3
  obtain ⟨hML, -, -, hMLdeg, hder⟩ := fact_2_2 F
  have hderQ : F - ML F ∈ CD Q D :=
    derivable_mono_both hQ (by
      have : 0 ≤ (p - 1) * d * t := Nat.zero_le _
      omega) hder
  refine ⟨ML F, (mem_restrictTotalDegree _ _ _).mpr (le_trans hMLdeg hFdeg), hML, ?_, ?_⟩
  · intro hm
    apply hFnot
    have := (CD Q D).add_mem hderQ hm
    simpa using this
  · intro ν i
    have hdegdiff : (F - ML F).totalDegree ≤ K :=
      le_trans (totalDegree_sub _ _) (max_le hFdeg (le_trans hMLdeg hFdeg))
    have hgP : (g ν i * rsProduct (q ν)).totalDegree ≤ d + t * ((p - 1) * d) :=
      le_trans (totalDegree_mul _ _) (Nat.add_le_add (hg ν i) (hqdeg ν))
    have hDt : (p - 1) * d * t = t * ((p - 1) * d) := by ring
    have h2 := (fact_2_1 Q D).2 (F - ML F) (g ν i * rsProduct (q ν)) hderQ (by omega)
    have h3 := (CD Q D).sub_mem (by
      have := hker ν i
      rw [show rsProduct (q ν) * g ν i * F = F * (g ν i * rsProduct (q ν)) by ring] at this
      exact this) h2
    rw [show ML F * g ν i * rsProduct (q ν) =
      F * (g ν i * rsProduct (q ν)) - (F - ML F) * (g ν i * rsProduct (q ν)) by ring]
    exact h3
