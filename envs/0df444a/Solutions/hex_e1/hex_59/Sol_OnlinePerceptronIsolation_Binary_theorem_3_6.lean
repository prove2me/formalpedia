-- Prove2me | solution 1 for OnlinePerceptronIsolation.Binary.theorem_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:23:41.821733+00:00
-- url     : https://prove2.me/submissions/1d59c8fb-08ca-4b94-9164-47615c476f99

import Theorems.hex_c7.hex_71.Thm_OnlinePerceptronIsolation_Binary_lemma_4_1
import Theorems.hex_06.hex_53.Thm_OnlinePerceptronIsolation_Binary_lemma_4_2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace P4
open OnlinePerceptronIsolation.Binary

/-- reindexing `(Fin m × Fin q) ⊕ (Fin m × Fin r) ≃ Fin m × Fin n` for `q + r = n`. -/
def P4_e1 (m q r n : ℕ) (h : q + r = n) : (Fin m × Fin q) ⊕ (Fin m × Fin r) ≃ Fin m × Fin n :=
  (Equiv.prodSumDistrib (Fin m) (Fin q) (Fin r)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (finSumFinEquiv.trans (finCongr h)))

/-- concatenation of a prefix block and a suffix block of columns. -/
def P4_J {m q r : ℕ} (n : ℕ) (h : q + r = n)
    (p : (Fin m × Fin q → ℝ) × (Fin m × Fin r → ℝ)) : Fin m × Fin n → ℝ :=
  fun ij => if hk : ij.2.val < q then p.1 (ij.1, ⟨ij.2.val, hk⟩)
    else p.2 (ij.1, ⟨ij.2.val - q, by have := ij.2.isLt; omega⟩)

noncomputable def P4_Phi (m q r n : ℕ) (h : q + r = n) :
    ((Fin m × Fin q → ℝ) × (Fin m × Fin r → ℝ)) ≃ᵐ (Fin m × Fin n → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin m × Fin q) ⊕ (Fin m × Fin r) => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin m × Fin n => ℝ) (P4_e1 m q r n h))

theorem P4_Phi_apply (m q r n : ℕ) (h : q + r = n)
    (p : (Fin m × Fin q → ℝ) × (Fin m × Fin r → ℝ)) : P4_Phi m q r n h p = P4_J n h p := by
  funext y
  obtain ⟨x, rfl⟩ := (P4_e1 m q r n h).surjective y
  simp only [P4_Phi, MeasurableEquiv.trans_apply]
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rcases x with ⟨i, k⟩ | ⟨i, l⟩
  · simp [P4_e1, P4_J, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  · simp [P4_e1, P4_J, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

theorem P4_Phi_mp (m q r n : ℕ) (h : q + r = n) :
    MeasurePreserving (P4_Phi m q r n h)
      ((ABPOnline.gaussMat m q).prod (ABPOnline.gaussMat m r)) (ABPOnline.gaussMat m n) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin m × Fin n => gaussianReal 0 1)
    (P4_e1 m q r n h)
  have h2 := (measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin m × Fin q) ⊕ (Fin m × Fin r) => gaussianReal 0 1)).symm
  exact h1.comp h2

theorem P4_sum_split (n q r : ℕ) (h : q + r = n) (f : Fin n → ℝ) :
    ∑ k, f k = ∑ k : Fin q, f ⟨k.val, by omega⟩ + ∑ l : Fin r, f ⟨q + l.val, by omega⟩ := by
  subst h
  rw [Fin.sum_univ_add]
  rfl

instance P4_prob (m k : ℕ) : IsProbabilityMeasure (ABPOnline.gaussMat m k) := by
  unfold ABPOnline.gaussMat; infer_instance

/-- prefix padded with zero suffix. -/
noncomputable def P4_pad {m q r : ℕ} (n : ℕ) (h : q + r = n) (P : Fin m × Fin q → ℝ) :
    Fin m × Fin n → ℝ := P4_J n h (P, 0)

/-- the prefix signs. -/
noncomputable def P4_sig {m n q r : ℕ} (h : q + r = n) (A : Fin n → (Fin m × Fin n → ℝ) → ℝ)
    (P : Fin m × Fin q → ℝ) (k : Fin q) : ℝ :=
  A ⟨k.val, by omega⟩ (P4_pad n h P)

/-- the parallel sign map `ϕ` determined by the prefix. -/
noncomputable def P4_phi {m n q r : ℕ} (h : q + r = n) (hr : 1 ≤ r)
    (A : Fin n → (Fin m × Fin n → ℝ) → ℝ)
    (P : Fin m × Fin q → ℝ) (y : Fin m → ℝ) : ℝ :=
  A ⟨q, by omega⟩ (fun ij => if ij.2.val < q then P4_pad n h P ij
    else if ij.2.val = q then y ij.1 else 0)

/-- the threshold `θ = (κ√n - G'σ')/√r`. -/
noncomputable def P4_theta {m n q r : ℕ} (h : q + r = n) (A : Fin n → (Fin m × Fin n → ℝ) → ℝ)
    (κ : ℝ) (P : Fin m × Fin q → ℝ) (j : Fin m) : ℝ :=
  (κ * Real.sqrt n - ∑ k : Fin q, P (j, k) * P4_sig h A P k) / Real.sqrt r

theorem P4_pad_meas {m q r : ℕ} (n : ℕ) (h : q + r = n) :
    Measurable (P4_pad (m := m) (q := q) (r := r) n h) := by
  refine measurable_pi_lambda _ fun ij => ?_
  unfold P4_pad P4_J
  split_ifs
  · exact (measurable_pi_apply _)
  · exact measurable_const

theorem P4_inner_meas {m n q r : ℕ} (h : q + r = n) (l : Fin r) :
    Measurable (fun p : (Fin m × Fin q → ℝ) × (Fin m × Fin r → ℝ) =>
      (fun ij : Fin m × Fin n => if ij.2.val < q then P4_pad n h p.1 ij
        else if ij.2.val = q then p.2 (ij.1, l) else 0)) := by
  refine measurable_pi_lambda _ fun ij => ?_
  split_ifs
  · exact ((measurable_pi_apply ij).comp (P4_pad_meas n h)).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact measurable_const

theorem P4_phi_meas {m n q r : ℕ} (h : q + r = n) (hr : 1 ≤ r)
    (A : Fin n → (Fin m × Fin n → ℝ) → ℝ) (hA : ABPOnline.IsOnlineAlg m n A)
    (P : Fin m × Fin q → ℝ) : Measurable (P4_phi h hr A P) := by
  unfold P4_phi
  refine (hA _).2.1.comp (measurable_pi_lambda _ fun ij => ?_)
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply _
  · exact measurable_const

theorem P4_z_meas {m n q r : ℕ} (h : q + r = n) (hr : 1 ≤ r)
    (A : Fin n → (Fin m × Fin n → ℝ) → ℝ) (hA : ABPOnline.IsOnlineAlg m n A) (l : Fin r) :
    Measurable (fun p : (Fin m × Fin q → ℝ) × (Fin m × Fin r → ℝ) =>
      P4_phi h hr A p.1 (fun j => p.2 (j, l))) := by
  unfold P4_phi
  exact (hA _).2.1.comp (P4_inner_meas h l)

theorem P4_theta_meas {m n q r : ℕ} (h : q + r = n)
    (A : Fin n → (Fin m × Fin n → ℝ) → ℝ) (hA : ABPOnline.IsOnlineAlg m n A) (κ : ℝ)
    (j : Fin m) : Measurable (fun P : Fin m × Fin q → ℝ => P4_theta h A κ P j) := by
  unfold P4_theta
  refine Measurable.div_const (measurable_const.sub (Finset.measurable_sum _ fun k _ => ?_)) _
  exact (measurable_pi_apply _).mul ((hA _).2.1.comp (P4_pad_meas n h))

/-- the conditional uniqueness set in product coordinates. -/
def P4_S {m n q r : ℕ} (h : q + r = n) (hr : 1 ≤ r) (A : Fin n → (Fin m × Fin n → ℝ) → ℝ)
    (κ : ℝ) : Set ((Fin m × Fin q → ℝ) × (Fin m × Fin r → ℝ)) :=
  {p | p.2 ∈ uniquenessEvent (P4_phi h hr A p.1) (P4_theta h A κ p.1)}

theorem P4_S_meas {m n q r : ℕ} (h : q + r = n) (hr : 1 ≤ r)
    (A : Fin n → (Fin m × Fin n → ℝ) → ℝ) (hA : ABPOnline.IsOnlineAlg m n A) (κ : ℝ) :
    MeasurableSet (P4_S h hr A κ) := by
  have hz := P4_z_meas h hr A hA
  have hth := P4_theta_meas h A hA κ
  have hsc : ∀ (z : (Fin m × Fin q → ℝ) × (Fin m × Fin r → ℝ) → Fin r → ℝ),
      (∀ l, Measurable fun p => z p l) → ∀ j : Fin m,
      Measurable (fun p : (Fin m × Fin q → ℝ) × (Fin m × Fin r → ℝ) =>
        signingScore p.2 (z p) j) := by
    intro z hzm j
    unfold signingScore
    refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
    exact (hzm i).mul ((measurable_pi_apply _).comp measurable_snd)
  have e : P4_S h hr A κ =
      (⋂ l : Fin r, ({p | P4_phi h hr A p.1 (fun j => p.2 (j, l)) = 1} ∪
          {p | P4_phi h hr A p.1 (fun j => p.2 (j, l)) = -1})) ∩
      (⋂ j : Fin m, {p | P4_theta h A κ p.1 j ≤
          signingScore p.2 (fun l => P4_phi h hr A p.1 (fun j => p.2 (j, l))) j}) ∩
      (⋂ z' ∈ Set.pi Set.univ (fun _ : Fin r => ({1, -1} : Set ℝ)),
        ((⋂ j : Fin m, {p : (Fin m × Fin q → ℝ) × (Fin m × Fin r → ℝ) |
            P4_theta h A κ p.1 j ≤ signingScore p.2 z' j})ᶜ ∪
          ⋂ l : Fin r, {p | z' l = P4_phi h hr A p.1 (fun j => p.2 (j, l))})) := by
    ext p
    simp only [P4_S, uniquenessEvent, IsSigning, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_implies, Pi.le_def, funext_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, fun z' hz' => ?_⟩
      by_cases hc : ∀ j, P4_theta h A κ p.1 j ≤ signingScore p.2 z' j
      · exact Or.inr (h3 z' hz' hc)
      · exact Or.inl hc
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, fun z' hz' hc => ?_⟩
      rcases h3 z' hz' with h4 | h4
      · exact absurd hc h4
      · exact h4
  rw [e]
  refine (MeasurableSet.inter (MeasurableSet.iInter fun l => ?_)
    (MeasurableSet.iInter fun j => ?_)).inter ?_
  · exact (measurableSet_eq_fun (hz l) measurable_const).union
      (measurableSet_eq_fun (hz l) measurable_const)
  · exact measurableSet_le ((hth j).comp measurable_fst) (hsc _ hz j)
  · refine MeasurableSet.biInter ?_ fun z' _ => ?_
    · exact (Set.Finite.pi (fun _ => Set.toFinite _)).countable
    · refine (MeasurableSet.iInter fun j => ?_).compl.union (MeasurableSet.iInter fun l => ?_)
      · exact measurableSet_le ((hth j).comp measurable_fst)
          (hsc (fun _ => z') (fun _ => measurable_const) j)
      · exact measurableSet_eq_fun measurable_const (hz l)

theorem P4_J_pre {m q r n : ℕ} (h : q + r = n) (p : (Fin m × Fin q → ℝ) × (Fin m × Fin r → ℝ))
    (i : Fin m) (k : Fin n) (hk : k.val < q) : P4_J n h p (i, k) = p.1 (i, ⟨k.val, hk⟩) := by
  simp [P4_J, hk]

theorem P4_J_suf {m q r n : ℕ} (h : q + r = n) (p : (Fin m × Fin q → ℝ) × (Fin m × Fin r → ℝ))
    (i : Fin m) (l : Fin r) : P4_J n h p (i, ⟨q + l.val, by omega⟩) = p.2 (i, l) := by
  simp [P4_J]

/-- the key inclusion: isolation + matching the baseline forces the uniqueness event. -/
theorem P4_incl {m n q r : ℕ} (h : q + r = n) (hr : 1 ≤ r) (κ hh : ℝ) (hrh : (r : ℝ) < hh)
    (A : Fin n → (Fin m × Fin n → ℝ) → ℝ) (hA : ABPOnline.IsOnlineAlg m n A)
    (p : (Fin m × Fin q → ℝ) × (Fin m × Fin r → ℝ))
    (hiso : IsIsolated (P4_J n h p) κ hh (fun i => A i (P4_J n h p)))
    (hmatch : (fun i => A i (P4_J n h p)) = suffixBaseline A r (P4_J n h p)) :
    p ∈ P4_S h hr A κ := by
  set G := P4_J n h p with hG
  set σ : Fin n → ℝ := fun i => A i G with hσ
  have hq : q = n - r := by omega
  -- (c) prefix signs
  have hc : ∀ k : Fin q, σ ⟨k.val, by omega⟩ = P4_sig h A p.1 k := by
    intro k
    simp only [hσ, P4_sig]
    apply (hA _).2.2
    intro i j hj
    have hjq : j.val < q := lt_of_le_of_lt hj k.isLt
    rw [hG, P4_pad, P4_J_pre h p i j hjq, P4_J_pre h _ i j hjq]
  -- (d) suffix signs
  have hd : ∀ l : Fin r, σ ⟨q + l.val, by omega⟩ = P4_phi h hr A p.1 (fun j => p.2 (j, l)) := by
    intro l
    have := congrFun hmatch ⟨q + l.val, by omega⟩
    rw [this]
    unfold suffixBaseline
    have hp : r ≤ n ∧ n - r < n := ⟨by omega, by omega⟩
    rw [dif_pos hp, if_neg (by simp; omega)]
    unfold P4_phi
    have hidx : (⟨n - r, hp.2⟩ : Fin n) = ⟨q, by omega⟩ := Fin.ext (by simp; omega)
    rw [hidx]
    congr 1
    funext ij
    by_cases h1 : ij.2.val < n - r
    · have h1' : ij.2.val < q := by omega
      rw [if_pos h1, if_pos h1', hG, P4_pad, P4_J_pre h p _ _ h1', P4_J_pre h _ _ _ h1']
    · have h1' : ¬ ij.2.val < q := by omega
      rw [if_neg h1, if_neg h1']
      by_cases h2 : ij.2.val = n - r
      · have h2' : ij.2.val = q := by omega
        rw [if_pos h2, if_pos h2', hG]
        exact P4_J_suf h p ij.1 l
      · have h2' : ¬ ij.2.val = q := by omega
        rw [if_neg h2, if_neg h2']
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  -- sum decomposition
  have hsum : ∀ (τ : Fin n → ℝ) (j : Fin m), ∑ k : Fin n, G (j, k) * τ k =
      ∑ k : Fin q, p.1 (j, k) * τ ⟨k.val, by omega⟩ +
        ∑ l : Fin r, p.2 (j, l) * τ ⟨q + l.val, by omega⟩ := by
    intro τ j
    rw [P4_sum_split n q r h]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hG, P4_J_pre h p j _ k.isLt]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [hG, P4_J_suf h p j l]
  have hsol := hiso.1
  simp only [P4_S, uniquenessEvent, Set.mem_ofPred_eq]
  refine ⟨fun l => (hA _).1 _, ?_, ?_⟩
  · -- θ ≤ score
    intro j
    unfold P4_theta signingScore
    have h1 := hsol.2 j
    rw [hsum σ j] at h1
    simp only [hc, hd] at h1
    gcongr
    have : ∑ l : Fin r, p.2 (j, l) * P4_phi h hr A p.1 (fun j => p.2 (j, l)) =
        ∑ l : Fin r, P4_phi h hr A p.1 (fun j => p.2 (j, l)) * p.2 (j, l) :=
      Finset.sum_congr rfl fun l _ => mul_comm _ _
    linarith
  · intro z' hz' hθ
    set τ : Fin n → ℝ := fun k => if hk : k.val < q then σ k
      else z' ⟨k.val - q, by have := k.isLt; omega⟩ with hτ
    have hτpre : ∀ k : Fin q, τ ⟨k.val, by omega⟩ = σ ⟨k.val, by omega⟩ := by
      intro k; simp [hτ]
    have hτsuf : ∀ l : Fin r, τ ⟨q + l.val, by omega⟩ = z' l := by
      intro l; simp [hτ]
    have hτsol : IsSolution G κ τ := by
      refine ⟨fun k => ?_, fun j => ?_⟩
      · simp only [hτ]
        split_ifs
        · exact (hA _).1 _
        · exact hz' _
      · rw [hsum τ j]
        simp only [hτpre, hτsuf, hc]
        have h1 := hθ j
        unfold P4_theta signingScore at h1
        rw [div_le_div_iff_of_pos_right hsr] at h1
        have : ∑ l : Fin r, p.2 (j, l) * z' l = ∑ l : Fin r, z' l * p.2 (j, l) :=
          Finset.sum_congr rfl fun l _ => mul_comm _ _
        linarith
    have hham : (hamming σ τ : ℝ) ≤ hh := by
      have : hamming σ τ ≤ r := by
        classical
        unfold hamming
        calc _ ≤ (Finset.univ.image (fun l : Fin r => (⟨q + l.val, by omega⟩ : Fin n))).card := by
              apply Finset.card_le_card
              intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              have hkq : ¬ k.val < q := by
                intro hkq; apply hk; simp [hτ, hkq]
              exact ⟨⟨k.val - q, by have := k.isLt; omega⟩, Fin.ext (by simp; omega)⟩
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = r := by simp
      have : (hamming σ τ : ℝ) ≤ r := by exact_mod_cast this
      linarith
    have heq : τ = σ := (hiso.2 τ).1 ⟨hτsol, hham⟩
    funext l
    rw [← hτsuf l, heq, hd l]

/-- glue: success ≤ mismatch + sup of uniqueness probabilities. -/
theorem P4_glue (m n r : ℕ) (κ hh bnd : ℝ) (hr : 1 ≤ r) (hrn : r < n) (hrh : (r : ℝ) < hh)
    (A : Fin n → (Fin m × Fin n → ℝ) → ℝ) (hA : ABPOnline.IsOnlineAlg m n A)
    (hU : ∀ ϕ : (Fin m → ℝ) → ℝ, Measurable ϕ → (∀ y, ϕ y = 1 ∨ ϕ y = -1) →
      ∀ θ : Fin m → ℝ, (ABPOnline.gaussMat m r).real (uniquenessEvent ϕ θ) ≤ bnd) :
    detSuccess A κ hh ≤ mismatchSuccess A κ hh r + bnd := by
  have h : n - r + r = n := by omega
  set q := n - r
  have hbnd : 0 ≤ bnd := le_trans measureReal_nonneg
    (hU (fun _ => 1) measurable_const (fun _ => Or.inl rfl) 0)
  set Φ := P4_Phi m q r n h
  have hmp : MeasurePreserving Φ.symm (ABPOnline.gaussMat m n)
      ((ABPOnline.gaussMat m q).prod (ABPOnline.gaussMat m r)) :=
    (P4_Phi_mp m q r n h).symm
  have hS := P4_S_meas h hr A hA κ
  -- the product measure of S
  have hSbd : ((ABPOnline.gaussMat m q).prod (ABPOnline.gaussMat m r)) (P4_S h hr A κ)
      ≤ ENNReal.ofReal bnd := by
    rw [Measure.prod_apply hS]
    calc ∫⁻ P, (ABPOnline.gaussMat m r) (Prod.mk P ⁻¹' P4_S h hr A κ) ∂(ABPOnline.gaussMat m q)
        ≤ ∫⁻ _, ENNReal.ofReal bnd ∂(ABPOnline.gaussMat m q) := by
          refine lintegral_mono fun P => ?_
          have := hU (P4_phi h hr A P) (P4_phi_meas h hr A hA P) (fun y => (hA _).1 _)
            (P4_theta h A κ P)
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal this
      _ = ENNReal.ofReal bnd := by simp
  have hsub : {G | IsIsolated G κ hh (fun i => A i G)} ⊆
      {G | IsIsolated G κ hh (fun i => A i G) ∧ (fun i => A i G) ≠ suffixBaseline A r G} ∪
        Φ.symm ⁻¹' P4_S h hr A κ := by
    intro G hG
    by_cases hm : (fun i => A i G) = suffixBaseline A r G
    · right
      have hGe : G = P4_J n h (Φ.symm G) := by
        rw [← P4_Phi_apply]; exact (Φ.apply_symm_apply G).symm
      simp only [Set.mem_preimage]
      rw [hGe] at hG hm
      exact P4_incl h hr κ hh hrh A hA _ hG hm
    · left; exact ⟨hG, hm⟩
  unfold detSuccess mismatchSuccess
  calc (ABPOnline.gaussMat m n).real {G | IsIsolated G κ hh (fun i => A i G)}
      ≤ (ABPOnline.gaussMat m n).real
          ({G | IsIsolated G κ hh (fun i => A i G) ∧ (fun i => A i G) ≠ suffixBaseline A r G} ∪
            Φ.symm ⁻¹' P4_S h hr A κ) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by
      gcongr
      rw [measureReal_def, hmp.measure_preimage hS.nullMeasurableSet]
      exact ENNReal.toReal_le_of_le_ofReal hbnd hSbd

theorem P4_pow4_rpow (L c : ℝ) (hL : 0 ≤ L) : (L ^ 4) ^ c = L ^ (4 * c) := by
  rw [← Real.rpow_natCast L 4, ← Real.rpow_mul hL]
  norm_num

/-- the uniform bound on the right side of Lemma 4.2 for `r ≥ √t · L⁴`. -/
theorem P4_fbound (m r : ℕ) (L t : ℝ) (hL : 1 ≤ L) (ht : 1 ≤ t) (hm : 1 ≤ m)
    (hmL : Real.log m ≤ 2 * L) (hr : Real.sqrt t * L ^ 4 ≤ r) :
    1 / (m : ℝ) + ((Real.log m) ^ (3 / 2 : ℝ) * Real.log r + (Real.log m) ^ 2) / Real.sqrt r
      + Real.log m / Real.sqrt r ≤
    1 / (m : ℝ) + 8 * 2 ^ (3 / 2 : ℝ) * (t ^ (3 / 16 : ℝ))⁻¹ + 6 * (t ^ (1 / 4 : ℝ))⁻¹ := by
  have hL0 : 0 ≤ L := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hℓ0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hsL : Real.sqrt t * L ^ 4 = t ^ (1 / 2 : ℝ) * L ^ 4 := by rw [Real.sqrt_eq_rpow]
  have hs1 : 1 ≤ t ^ (1 / 2 : ℝ) * L ^ 4 := by
    have := Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 1 / 2)
    have : 1 ≤ L ^ 4 := one_le_pow₀ hL
    nlinarith
  have hr' : t ^ (1 / 2 : ℝ) * L ^ 4 ≤ (r : ℝ) := hsL ▸ hr
  have hrpos : 0 < (r : ℝ) := by linarith
  have hspos : 0 < t ^ (1 / 2 : ℝ) * L ^ 4 := by linarith
  have hpowr : ∀ c : ℝ, 0 ≤ c → t ^ (c / 2) * L ^ (4 * c) ≤ (r : ℝ) ^ c := by
    intro c hc
    have := Real.rpow_le_rpow hspos.le hr' hc
    rw [Real.mul_rpow (Real.rpow_nonneg ht0 _) (by positivity), ← Real.rpow_mul ht0,
      P4_pow4_rpow L c hL0] at this
    convert this using 2; ring_nf
  -- √r ≥ t^{1/4} L²
  have hsr : t ^ (1 / 4 : ℝ) * L ^ 2 ≤ Real.sqrt r := by
    have := hpowr (1 / 2) (by norm_num)
    rw [Real.sqrt_eq_rpow]
    convert this using 2
    · norm_num
    · rw [show (4 : ℝ) * (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have ht4 : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hden : 0 < t ^ (1 / 4 : ℝ) * L ^ 2 := by positivity
  have hsqr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  -- T4
  have T4 : Real.log m / Real.sqrt r ≤ 2 * (t ^ (1 / 4 : ℝ))⁻¹ := by
    rw [div_le_iff₀ hsqr]
    have : 2 * (t ^ (1 / 4 : ℝ))⁻¹ * (t ^ (1 / 4 : ℝ) * L ^ 2) = 2 * L ^ 2 := by
      field_simp
    have h2 : 2 * (t ^ (1 / 4 : ℝ))⁻¹ * (t ^ (1 / 4 : ℝ) * L ^ 2) ≤
        2 * (t ^ (1 / 4 : ℝ))⁻¹ * Real.sqrt r :=
      mul_le_mul_of_nonneg_left hsr (by positivity)
    nlinarith
  -- T3
  have T3 : (Real.log m) ^ 2 / Real.sqrt r ≤ 4 * (t ^ (1 / 4 : ℝ))⁻¹ := by
    rw [div_le_iff₀ hsqr]
    have : 4 * (t ^ (1 / 4 : ℝ))⁻¹ * (t ^ (1 / 4 : ℝ) * L ^ 2) = 4 * L ^ 2 := by
      field_simp
    have h2 : 4 * (t ^ (1 / 4 : ℝ))⁻¹ * (t ^ (1 / 4 : ℝ) * L ^ 2) ≤
        4 * (t ^ (1 / 4 : ℝ))⁻¹ * Real.sqrt r :=
      mul_le_mul_of_nonneg_left hsr (by positivity)
    have : (Real.log m) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hℓ0 hmL 2
    nlinarith
  -- T2
  have T2 : (Real.log m) ^ (3 / 2 : ℝ) * Real.log r / Real.sqrt r ≤
      8 * 2 ^ (3 / 2 : ℝ) * (t ^ (3 / 16 : ℝ))⁻¹ := by
    have hlogr : Real.log r ≤ 8 * (r : ℝ) ^ (1 / 8 : ℝ) := by
      have := Real.log_le_rpow_div hrpos.le (by norm_num : (0:ℝ) < 1 / 8)
      linarith [show (r : ℝ) ^ (1 / 8 : ℝ) / (1 / 8) = 8 * (r : ℝ) ^ (1 / 8 : ℝ) by ring]
    have hlogr0 : 0 ≤ Real.log r := Real.log_nonneg (by
      have : (1 : ℝ) ≤ r := by linarith
      exact this)
    have h38 : t ^ (3 / 16 : ℝ) * L ^ (3 / 2 : ℝ) ≤ (r : ℝ) ^ (3 / 8 : ℝ) := by
      have := hpowr (3 / 8) (by norm_num)
      convert this using 2 <;> norm_num
    have hℓ32 : (Real.log m) ^ (3 / 2 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hL0]
      exact Real.rpow_le_rpow hℓ0 hmL (by norm_num)
    have hsplit : (r : ℝ) ^ (1 / 8 : ℝ) / Real.sqrt r = ((r : ℝ) ^ (3 / 8 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hrpos, ← Real.rpow_neg hrpos.le]
      norm_num
    have hL32 : 0 < L ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have ht316 : 0 < t ^ (3 / 16 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hr38 : 0 < (r : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hrpos _
    calc (Real.log m) ^ (3 / 2 : ℝ) * Real.log r / Real.sqrt r
        ≤ (Real.log m) ^ (3 / 2 : ℝ) * (8 * (r : ℝ) ^ (1 / 8 : ℝ)) / Real.sqrt r := by
          gcongr
      _ = 8 * (Real.log m) ^ (3 / 2 : ℝ) * ((r : ℝ) ^ (3 / 8 : ℝ))⁻¹ := by
          rw [← hsplit]; ring
      _ ≤ 8 * (2 ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ)) *
            (t ^ (3 / 16 : ℝ) * L ^ (3 / 2 : ℝ))⁻¹ := by
          gcongr
      _ = 8 * 2 ^ (3 / 2 : ℝ) * (t ^ (3 / 16 : ℝ))⁻¹ := by
          field_simp
  have : ((Real.log m) ^ (3 / 2 : ℝ) * Real.log r + (Real.log m) ^ 2) / Real.sqrt r =
      (Real.log m) ^ (3 / 2 : ℝ) * Real.log r / Real.sqrt r + (Real.log m) ^ 2 / Real.sqrt r := by
    ring
  rw [this]
  linarith

end P4

open OnlinePerceptronIsolation.Binary P4 in
theorem solution (α κ : ℝ) (hα : 0 < α) (h : ℕ → ℝ)
    (hgrowth : Tendsto (fun n => h n / (Real.log n) ^ 4) atTop atTop)
    (hsublinear : ∀ᶠ n : ℕ in atTop, h n < n) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ A : Fin n → (Fin ⌊α * n⌋₊ × Fin n → ℝ) → ℝ,
        ABPOnline.IsOnlineAlg ⌊α * n⌋₊ n A → detSuccess A κ (h n) < ε := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := lemma_4_2
  set t : ℕ → ℝ := fun n => h n / (Real.log n) ^ 4 with ht
  set s : ℕ → ℝ := fun n => Real.sqrt (t n) * (Real.log n) ^ 4 with hs
  set a : ℕ → ℕ := fun n => max 1 ⌈s n⌉₊ with ha
  have hL : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have := Real.exp_one_lt_d9
    linarith
  have ht9 : ∀ᶠ n in atTop, 9 ≤ t n := hgrowth.eventually_ge_atTop 9
  have hhv : ∀ᶠ n in atTop, h n = t n * Real.log n ^ 4 := by
    filter_upwards [hL] with n hn
    have : Real.log n ^ 4 ≠ 0 := by positivity
    simp only [ht]; field_simp
  have hh : Tendsto h atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hgrowth
    filter_upwards [hL, ht9, hhv] with n hn ht9 hhv
    have hL4 : 1 ≤ Real.log n ^ 4 := one_le_pow₀ hn
    show t n ≤ h n
    rw [hhv]; nlinarith
  have hratio : Tendsto (fun n => (a n : ℝ) / h n) atTop (𝓝 0) := by
    have hu : Tendsto (fun n => (Real.sqrt (t n))⁻¹ + 2 * (h n)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (Real.sqrt (t n))⁻¹) atTop (𝓝 0) :=
        (Real.tendsto_sqrt_atTop.comp hgrowth).inv_tendsto_atTop
      have h2 : Tendsto (fun n => (h n)⁻¹) atTop (𝓝 0) := hh.inv_tendsto_atTop
      simpa using h1.add (h2.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hh.eventually_gt_atTop 0] with n hn
      positivity
    · filter_upwards [hL, ht9, hhv] with n hn ht9 hhv
      have hspos : 0 ≤ s n := by positivity
      have hsq : Real.sqrt (t n) * Real.sqrt (t n) = t n := Real.mul_self_sqrt (by linarith)
      have hsqp : 0 < Real.sqrt (t n) := Real.sqrt_pos.mpr (by linarith)
      have hhpos : 0 < h n := by rw [hhv]; positivity
      have ha2 : (a n : ℝ) ≤ s n + 2 := by
        have h1 : (⌈s n⌉₊ : ℝ) < s n + 1 := Nat.ceil_lt_add_one hspos
        have h2 : (a n : ℝ) ≤ 1 + ⌈s n⌉₊ := by
          simp only [ha]
          rcases le_total 1 ⌈s n⌉₊ with hc | hc
          · rw [max_eq_right hc]; linarith
          · rw [max_eq_left hc]; simp
        linarith
      rw [div_le_iff₀ hhpos]
      have : ((Real.sqrt (t n))⁻¹ + 2 * (h n)⁻¹) * h n = s n + 2 := by
        have e1 : (Real.sqrt (t n))⁻¹ * h n = Real.sqrt (t n) * Real.log n ^ 4 := by
          rw [hhv, show t n * Real.log n ^ 4 =
            Real.sqrt (t n) * (Real.sqrt (t n) * Real.log n ^ 4) by rw [← mul_assoc, hsq]]
          field_simp
        have e2 : 2 * (h n)⁻¹ * h n = 2 := by field_simp
        calc ((Real.sqrt (t n))⁻¹ + 2 * (h n)⁻¹) * h n
            = (Real.sqrt (t n))⁻¹ * h n + 2 * (h n)⁻¹ * h n := by ring
          _ = s n + 2 := by rw [e1, e2]
      linarith
  obtain ⟨-, hHinv, N1, hN1⟩ :=
    lemma_4_1 h a hh hsublinear (fun n => le_max_left _ _) hratio
  -- m(n) facts
  have hmtend : Tendsto (fun n : ℕ => ⌊α * n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hα)
  have hm3 : ∀ᶠ n : ℕ in atTop, 3 ≤ ⌊α * n⌋₊ := hmtend.eventually_ge_atTop 3
  have hmL : ∀ᶠ n : ℕ in atTop, Real.log ⌊α * n⌋₊ ≤ 2 * Real.log n := by
    filter_upwards [hm3, eventually_ge_atTop ⌈α⌉₊, eventually_ge_atTop 1] with n hm hnα hn1
    have hmpos : (0 : ℝ) < ⌊α * n⌋₊ := by exact_mod_cast (by omega : 0 < ⌊α * n⌋₊)
    have hn : (α : ℝ) ≤ n := le_trans (Nat.le_ceil α) (by exact_mod_cast hnα)
    have : (⌊α * n⌋₊ : ℝ) ≤ (n : ℝ) ^ 2 := by
      have := Nat.floor_le (by positivity : 0 ≤ α * n)
      have hn0 : (0 : ℝ) ≤ n := by positivity
      nlinarith
    calc Real.log ⌊α * n⌋₊ ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hmpos this
      _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  -- the bound g → 0
  set g : ℕ → ℝ := fun n => C * (1 / (⌊α * n⌋₊ : ℝ) + 8 * 2 ^ (3 / 2 : ℝ) * (t n ^ (3 / 16 : ℝ))⁻¹
    + 6 * (t n ^ (1 / 4 : ℝ))⁻¹) with hg
  have hgt : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (⌊α * n⌋₊ : ℝ)) atTop (𝓝 0) := by
      have := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hmtend).inv_tendsto_atTop
      refine this.congr fun n => ?_
      simp [one_div]
    have h2 : Tendsto (fun n => (t n ^ (3 / 16 : ℝ))⁻¹) atTop (𝓝 0) :=
      ((tendsto_rpow_atTop (by norm_num)).comp hgrowth).inv_tendsto_atTop
    have h3 : Tendsto (fun n => (t n ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
      ((tendsto_rpow_atTop (by norm_num)).comp hgrowth).inv_tendsto_atTop
    have := ((h1.add (h2.const_mul (8 * 2 ^ (3 / 2 : ℝ)))).add (h3.const_mul 6)).const_mul C
    simpa [hg] using this
  have hgε : ∀ᶠ n in atTop, g n < ε / 2 := hgt.eventually (gt_mem_nhds (by linarith))
  have hHε : ∀ᶠ n in atTop, (harmonicWindow (a n) (h n))⁻¹ < ε / 2 :=
    hHinv.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hL.and (ht9.and (hm3.and (hmL.and (hgε.and hHε)))))
  refine ⟨max N1 N2, fun n hn A hA => ?_⟩
  obtain ⟨hLn, ht9n, hm3n, hmLn, hgn, hHn⟩ := hN2 n (le_of_max_le_right hn)
  obtain ⟨r, har, -, hrh, hrn, hmis⟩ := hN1 n (le_of_max_le_left hn) _ κ A hA
  have hsr : s n ≤ r := by
    have h1 : s n ≤ ⌈s n⌉₊ := Nat.le_ceil _
    have h2 : ⌈s n⌉₊ ≤ r := le_trans (le_max_right _ _) har
    have h3 : ((⌈s n⌉₊ : ℕ) : ℝ) ≤ r := by exact_mod_cast h2
    linarith
  have hs3 : (3 : ℝ) ≤ s n := by
    have h1 : (3 : ℝ) ≤ Real.sqrt (t n) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have h2 : 1 ≤ Real.log n ^ 4 := one_le_pow₀ hLn
    simp only [hs]; nlinarith
  have hr3 : 3 ≤ r := by
    have : (3 : ℝ) ≤ r := le_trans hs3 hsr
    exact_mod_cast this
  have hglue := P4_glue ⌊α * n⌋₊ n r κ (h n) _ (by omega) hrn hrh A hA
    (hC ⌊α * n⌋₊ r hm3n hr3)
  have hf := P4_fbound ⌊α * n⌋₊ r (Real.log n) (t n) hLn (by linarith) (by omega) hmLn hsr
  have hfC := mul_le_mul_of_nonneg_left hf hC0.le
  have : C * (1 / (⌊α * n⌋₊ : ℝ) + 8 * 2 ^ (3 / 2 : ℝ) * (t n ^ (3 / 16 : ℝ))⁻¹
      + 6 * (t n ^ (1 / 4 : ℝ))⁻¹) = g n := rfl
  linarith
