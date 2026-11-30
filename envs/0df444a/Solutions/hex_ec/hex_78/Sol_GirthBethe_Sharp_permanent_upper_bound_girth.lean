-- Prove2me | solution 1 for GirthBethe.Sharp.permanent_upper_bound_girth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:25:51.585131+00:00
-- url     : https://prove2.me/submissions/ee98d56e-1e80-430a-9830-ce9c2d7e4a3e

import Mathlib
import Definitions.hex_1e.hex_39.Def_GirthBethe_Sharp_BethePermanent
import Theorems.hex_64.hex_45.Thm_GirthBethe_Sharp_matching_entropy_girth_bound
import Theorems.hex_5e.hex_7a.Thm_GirthBethe_Sharp_bethe_variational_formula
import Theorems.hex_18.hex_10.Thm_GirthBethe_Sharp_anari_rezaei_functional_bound
import Theorems.hex_4a.hex_a5.Thm_GirthBethe_Sharp_localFun_embedding_invariant
import Theorems.hex_c9.hex_f3.Thm_GirthBethe_Sharp_matchZ_law_bridge

open Finset GirthBethe.Sharp

namespace GBx_UP

variable {n : ℕ}

lemma inc_self {L R : Type*} {E : Finset (L × R)} (e : Edge E) : Inc (Sum.inl e.1.1) e.1 := rfl

lemma fracPM_le_one {L R : Type*} [Fintype L] [Fintype R] {E : Finset (L × R)} {p : Edge E → ℝ}
    (hp : p ∈ fracPM E) (e : Edge E) : p e ≤ 1 := by
  have h := hp.2 (Sum.inl e.1.1)
  have : p (⟨e, inc_self e⟩ : IncEdge E (Sum.inl e.1.1)).1 ≤ ∑ f : IncEdge E (Sum.inl e.1.1), p f.1 :=
    Finset.single_le_sum (f := fun f : IncEdge E (Sum.inl e.1.1) => p f.1)
      (fun f _ => hp.1 f.1) (Finset.mem_univ _)
  simpa [h] using this

lemma supp_pos (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (e : Edge (supportEdges A)) : 0 < A e.1.1 e.1.2 := by
  have h := e.2
  simp only [supportEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact lt_of_le_of_ne (hA _ _) (Ne.symm h)

/-- the variational objective -/
noncomputable def fobj (A : Matrix (Fin n) (Fin n) ℝ) (q : Edge (supportEdges A) → ℝ) : ℝ :=
  ∑ e : Edge (supportEdges A), q e * Real.log (A e.1.1 e.1.2) + betheEntropy (supportEdges A) q

lemma factor_eq (a x : ℝ) (ha : 0 < a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (a / x) ^ x * (1 - x) ^ (1 - x) =
      Real.exp (x * Real.log a + (-(x * Real.log x) + (1 - x) * Real.log (1 - x))) := by
  have h2 : (1 - x) ^ (1 - x) = Real.exp ((1 - x) * Real.log (1 - x)) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hx1) with h | h
    · rw [← h]; simp
    · rw [Real.rpow_def_of_pos h]; ring_nf
  rcases eq_or_lt_of_le hx0 with h | h
  · subst h; simp
  · rw [Real.rpow_def_of_pos (div_pos ha h), h2, ← Real.exp_add, Real.log_div ha.ne' h.ne']
    congr 1; ring

lemma obj_eq (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (p : Edge (supportEdges A) → ℝ) (hp : p ∈ fracPM (supportEdges A)) :
    betheObjective A p = Real.exp (fobj A p) := by
  unfold betheObjective fobj betheEntropy
  rw [← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  exact factor_eq _ _ (supp_pos A hA e) (hp.1 e) (fracPM_le_one hp e)

lemma fobj_cont (A : Matrix (Fin n) (Fin n) ℝ) : Continuous (fobj A) := by
  have : fobj A = fun q => ∑ e : Edge (supportEdges A), (q e * Real.log (A e.1.1 e.1.2)) +
      ∑ e : Edge (supportEdges A), (Real.negMulLog (q e) - Real.negMulLog (1 - q e)) := by
    funext q; unfold fobj betheEntropy; congr 1
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [Real.negMulLog]; ring
  rw [this]
  refine Continuous.add (continuous_finsetSum _ fun e _ => ?_) (continuous_finsetSum _ fun e _ => ?_)
  · exact (continuous_apply e).mul continuous_const
  · exact (Real.continuous_negMulLog.comp (continuous_apply e)).sub
      (Real.continuous_negMulLog.comp (continuous_const.sub (continuous_apply e)))

lemma fracPM_compact {L R : Type*} [Fintype L] [Fintype R] (E : Finset (L × R)) :
    IsCompact (fracPM E) := by
  have hsub : fracPM E ⊆ Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1) := by
    intro p hp e _
    -- need p e ≤ 1
    have h := hp.2 (Sum.inl e.1.1)
    have : p (⟨e, rfl⟩ : IncEdge E (Sum.inl e.1.1)).1 ≤ ∑ f : IncEdge E (Sum.inl e.1.1), p f.1 :=
      Finset.single_le_sum (f := fun f : IncEdge E (Sum.inl e.1.1) => p f.1)
        (fun f _ => hp.1 f.1) (Finset.mem_univ _)
    exact ⟨hp.1 e, by simpa [h] using this⟩
  refine (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {p : Edge E → ℝ | ∀ e, 0 ≤ p e} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
  have h2 : IsClosed {p : Edge E → ℝ | ∀ v : L ⊕ R, ∑ e : IncEdge E v, p e.1 = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_eq
      (continuous_finsetSum _ fun e _ => continuous_apply _) continuous_const
  exact h1.inter h2


lemma bethe_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ bethe A ∧ ((fracPM (supportEdges A)).Nonempty → 0 < bethe A) := by
  by_cases hPM : (fracPM (supportEdges A)).Nonempty
  · obtain ⟨p0, hp0, hmax⟩ := (fracPM_compact (supportEdges A)).exists_isMaxOn hPM
      (fobj_cont A).continuousOn
    have hG : IsGreatest (betheObjective A '' fracPM (supportEdges A)) (Real.exp (fobj A p0)) := by
      refine ⟨⟨p0, hp0, obj_eq A hA p0 hp0⟩, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      rw [obj_eq A hA p hp]
      exact Real.exp_le_exp.mpr (hmax hp)
    have hb : bethe A = Real.exp (fobj A p0) := by
      unfold bethe; rw [if_pos hPM]; exact hG.csSup_eq
    rw [hb]; exact ⟨(Real.exp_pos _).le, fun _ => Real.exp_pos _⟩
  · have : bethe A = 0 := by unfold bethe; rw [if_neg hPM]
    exact ⟨this.ge, fun h => absurd h hPM⟩

lemma perm_eq (A : Matrix (Fin n) (Fin n) ℝ) :
    A.permanent = ∑ σ : PerfMatching (supportEdges A), ∏ u, A u (σ.1 u) := by
  rw [Matrix.permanent]
  have h1 : ∀ σ : Equiv.Perm (Fin n), ∏ i, A (σ i) i = ∏ j, A j (σ.symm j) := fun σ => by
    rw [← Equiv.prod_comp σ (fun j => A j (σ.symm j))]; simp
  simp_rw [h1]
  rw [Fintype.sum_bijective (fun σ : Equiv.Perm (Fin n) => σ.symm) Equiv.symm_bijective
    (fun σ => ∏ j, A j (σ.symm j)) (fun τ => ∏ j, A j (τ j)) (fun σ => by simp)]
  classical
  rw [← Finset.sum_filter_of_ne (p := fun τ : Equiv.Perm (Fin n) => ∀ u, (u, τ u) ∈ supportEdges A)]
  · exact Finset.sum_subtype (F := instFintypePerfMatching (supportEdges A)) _ (fun τ => by simp) _
  · intro τ _ hne u
    rw [Finset.prod_ne_zero_iff] at hne
    simpa [supportEdges] using hne u (Finset.mem_univ _)

lemma law_weighted {Ω α : Type*} [Fintype Ω] [Fintype α] (P : Ω → ℝ) (U : Ω → α) (h : α → ℝ) :
    ∑ a, law P U a * h a = ∑ ω, P ω * h (U ω) := by
  classical
  unfold law
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ U (fun ω => P ω * h (U ω))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Finset.sum_congr (by ext; simp) (fun ω hω => ?_)
  simp only [Finset.mem_filter] at hω; rw [hω.2]

lemma law_total {Ω α : Type*} [Fintype Ω] [Fintype α] (P : Ω → ℝ) (U : Ω → α) :
    ∑ a, law P U a = ∑ ω, P ω := by
  have := law_weighted P U (fun _ => 1); simpa using this

lemma sum_inc_left {L R : Type*} [Fintype L] [Fintype R] (E : Finset (L × R)) (F : Edge E → ℝ) :
    ∑ u : L, ∑ f : IncEdge E (Sum.inl u), F f.1 = ∑ e : Edge E, F e := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun e : Edge E => e.1.1) F]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  exact (Finset.sum_subtype (F := instFintypeIncEdge E (Sum.inl u)) _
    (fun e => by simp [Inc]) F).symm

lemma ar_bound_general {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (hq : q ∈ stdSimplex ℝ ι) : anariRezaei q ≤ Real.log 2 / 2 := by
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hd : 1 ≤ Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with h | h
    · exfalso; have := hq.2; simp at this
    · exact Fintype.card_pos
  have hmem : q ∘ e ∈ stdSimplex ℝ (Fin (Fintype.card ι)) := by
    refine ⟨fun i => hq.1 _, ?_⟩
    simpa [Function.comp] using (Equiv.sum_comp e q).trans hq.2
  have h1 := (anari_rezaei_functional_bound).1 _ hd _ hmem
  have h2 := (localFun_embedding_invariant e.toEmbedding q (fun x hx => absurd
    (by simpa using (⟨e.symm x, by simp⟩ : ∃ y, e y = x)) hx)).2.2.2.1
  have : (q ∘ ⇑e.toEmbedding) = q ∘ e := rfl
  rw [this] at h2
  rw [← h2]; exact h1

end GBx_UP

open GBx_UP in
theorem solution (n : ℕ) (hn : 0 < n) (g : ℕ) (hg : Even g) (hg4 : 4 ≤ g)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hgirth : (g : ℕ∞) ≤ (supportGraph A).egirth) :
    A.permanent ≤ (2 : ℝ) ^ ((2 * n : ℝ) / g) * bethe A := by
  set E := supportEdges A with hE
  have hrpow : 0 < (2 : ℝ) ^ ((2 * n : ℝ) / g) := Real.rpow_pos_of_pos (by norm_num) _
  have hW : ∀ σ : PerfMatching E, 0 < ∏ u, A u (σ.1 u) := fun σ =>
    Finset.prod_pos (fun u _ => supp_pos A hA ⟨_, σ.2 u⟩)
  rcases le_or_gt A.permanent 0 with h0 | hpos
  · exact h0.trans (mul_nonneg hrpow.le (bethe_nonneg A hA).1)
  set per := A.permanent with hper
  set μ : PerfMatching E → ℝ := fun σ => (∏ u, A u (σ.1 u)) / per with hμdef
  have hμpos : ∀ σ, 0 < μ σ := fun σ => div_pos (hW σ) hpos
  have hμ : μ ∈ stdSimplex ℝ (PerfMatching E) := by
    refine ⟨fun σ => (hμpos σ).le, ?_⟩
    simp only [hμdef, ← Finset.sum_div]
    rw [← perm_eq A]; exact div_self hpos.ne'
  set p := edgeMarg μ with hp
  have hloc : ∀ v, localVec p v ∈ stdSimplex ℝ (IncEdge E v) := by
    intro v
    rw [← (matchZ_law_bridge E μ v ⟨0, hn⟩ ⟨0, hn⟩).1]
    · refine ⟨fun a => Finset.sum_nonneg (fun ω _ => (hμpos ω).le), ?_⟩
      rw [law_total]; exact hμ.2
  have hpPM : p ∈ fracPM E :=
    ⟨fun e => Finset.sum_nonneg (fun ω _ => (hμpos ω).le), fun v => (hloc v).2⟩
  -- entropy of the Gibbs law
  have hsh : shannon μ = Real.log per - ∑ e : Edge E, p e * Real.log (A e.1.1 e.1.2) := by
    have h1 : ∀ σ : PerfMatching E, Real.negMulLog (μ σ) =
        μ σ * Real.log per - μ σ * ∑ u, Real.log (A u (σ.1 u)) := by
      intro σ
      rw [Real.negMulLog, hμdef]; dsimp only
      rw [Real.log_div (hW σ).ne' hpos.ne', Real.log_prod (fun u _ => (supp_pos A hA ⟨_, σ.2 u⟩).ne')]
      ring
    have h2 : ∀ u : Fin n, ∑ σ : PerfMatching E, μ σ * Real.log (A u (σ.1 u)) =
        ∑ f : IncEdge E (Sum.inl u), p f.1 * Real.log (A f.1.1.1 f.1.1.2) := by
      intro u
      have := law_weighted μ (matchZ (Sum.inl u))
        (fun f : IncEdge E (Sum.inl u) => Real.log (A f.1.1.1 f.1.1.2))
      rw [(matchZ_law_bridge E μ (Sum.inl u) ⟨0, hn⟩ ⟨0, hn⟩).1] at this
      exact this.symm
    unfold shannon FuchsThesis.Types.entropy
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.2, one_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [h2]
    rw [sum_inc_left E (fun e => p e * Real.log (A e.1.1 e.1.2))]
  have hT := (matching_entropy_girth_bound E g hg hg4 hgirth μ hμ).1
  have hV := (bethe_variational_formula n hn A hA ⟨p, hpPM⟩).2 ⟨p, hpPM, rfl⟩
  have hF : ∑ v : Fin n ⊕ Fin n, anariRezaei (localVec p v) ≤ (2 * n : ℝ) * (Real.log 2 / 2) := by
    calc ∑ v : Fin n ⊕ Fin n, anariRezaei (localVec p v)
        ≤ ∑ _v : Fin n ⊕ Fin n, Real.log 2 / 2 :=
          Finset.sum_le_sum (fun v _ => ar_bound_general _ (hloc v))
      _ = (2 * n : ℝ) * (Real.log 2 / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hlog : Real.log per ≤ Real.log (bethe A) + (2 * n : ℝ) / g * Real.log 2 := by
    have hphi : phi g E (edgeMarg μ) = betheEntropy E p +
        (2 / (g : ℝ)) * ∑ v : Fin n ⊕ Fin n, anariRezaei (localVec p v) := rfl
    have hF' : (2 / (g : ℝ)) * ∑ v : Fin n ⊕ Fin n, anariRezaei (localVec p v) ≤
        (2 * n : ℝ) / g * Real.log 2 := by
      calc (2 / (g : ℝ)) * ∑ v : Fin n ⊕ Fin n, anariRezaei (localVec p v)
          ≤ (2 / (g : ℝ)) * ((2 * n : ℝ) * (Real.log 2 / 2)) :=
            mul_le_mul_of_nonneg_left hF (by positivity)
        _ = (2 * n : ℝ) / g * Real.log 2 := by field_simp
    have : shannon μ + ∑ e : Edge E, p e * Real.log (A e.1.1 e.1.2) = Real.log per := by
      rw [hsh]; ring
    simp only at hV
    linarith
  have hb := (bethe_nonneg A hA).2 ⟨p, hpPM⟩
  calc per = Real.exp (Real.log per) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (Real.log (bethe A) + (2 * n : ℝ) / g * Real.log 2) := Real.exp_le_exp.mpr hlog
    _ = (2 : ℝ) ^ ((2 * n : ℝ) / g) * bethe A := by
        rw [Real.exp_add, Real.exp_log hb, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
        ring_nf
