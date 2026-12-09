-- Prove2me | solution 1 for AgnGaussTomo.theorem_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T02:01:37.256114+00:00
-- url     : https://prove2.me/submissions/3baa7e3e-3d4b-414a-addd-034f3d543f3e

import Mathlib
import Theorems.hex_ab.hex_81.Thm_AgnGaussTomo_adaptive_protocol_composition
import Definitions.hex_8e.hex_cb.Def_AgnGaussTomo_LL
import Theorems.hex_6f.hex_e9.Thm_AgnGaussTomo_proposition_3_15
import Theorems.hex_37.hex_26.Thm_AgnGaussTomo_pure_gaussian_continuation
import Theorems.hex_02.hex_70.Thm_AgnGaussTomo_indexed_pure_warm_start
import Theorems.hex_f2.hex_ed.Thm_AgnGaussTomo_pure_reference_infidelity_estimates
import Theorems.hex_66.hex_7d.Thm_AgnGaussTomo_trace_dist_pure_reference
import Theorems.hex_18.hex_18.Thm_BosonicResources_pure_covariance_realization

namespace AgnGaussTomo.Relabel
open MeasureTheory ProbabilityTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal
noncomputable section

abbrev Hist (O : Type) (N : ℕ) := Fin N → O

def coordinates {A B : Type} (f : A → B) (t : ℕ) (x : Hist A t) : Hist B t := f ∘ x

lemma measurable_coordinates {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {f : A → B}
    (hf : Measurable f) (t : ℕ) : Measurable (coordinates f t) :=
  measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)

/-- Relabel all outcomes of a POVM by a measurable function. -/
private def pushPOVM {I A B : Type} [DecidableEq I] [MeasurableSpace A] [MeasurableSpace B]
    (P : FockPOVM I A) (f : A → B) (hf : Measurable f) : FockPOVM I B where
  effect E := P.effect (f ⁻¹' E)
  effect_form E hE := P.effect_form _ (hf hE)
  effect_univ := by simpa using P.effect_univ
  law ρ := (P.law ρ).map f
  law_prob ρ h := by
    have := P.law_prob ρ h
    exact Measure.isProbabilityMeasure_map hf.aemeasurable
  law_born ρ h E hE := by rw [Measure.map_apply hf hE]; exact P.law_born ρ h _ (hf hE)

def scheme {n N : ℕ} {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (S : AdaptiveScheme n N A) (f : A → B) (g : B → A) (hf : Measurable f) (hg : Measurable g) :
    AdaptiveScheme n N B where
  povm t x := pushPOVM (S.povm t (coordinates g t x)) f hf
  round ρ t := ((S.round ρ t).comap (coordinates g t) (measurable_coordinates hg t)).map f
  round_markov ρ t := by
    have := S.round_markov ρ t
    exact Kernel.IsMarkovKernel.map _ hf
  round_born ρ h t x := by
    rw [Kernel.map_apply _ hf,Kernel.comap_apply,S.round_born _ h]
    rfl

private def snoc {A : Type} {t : ℕ} (p : Hist A t × A) : Hist A (t+1) := Fin.snoc (α:=fun _ => A) p.1 p.2

private lemma msn {A : Type} [MeasurableSpace A] (k : ℕ) : Measurable (snoc (A:=A) (t:=k)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snoc] using (measurable_snd : Measurable (Prod.snd : Hist A k × A → A))
  · simp only [snoc, Fin.snoc_castSucc]
    exact (measurable_pi_apply (X := fun _ : Fin k => A) j).comp measurable_fst

private lemma prob {A : Type} [MeasurableSpace A] {N : ℕ}
    (K : (i : Fin N) → Kernel (Hist A i) A) (hK : ∀ i, IsMarkovKernel (K i))
    (t : ℕ) (ht : t ≤ N) : IsProbabilityMeasure (sequentialLaw K t ht) := by
  induction t with
  | zero => dsimp [sequentialLaw]; infer_instance
  | succ t ih =>
    have := ih (Nat.le_of_succ_le ht)
    have := hK ⟨t,ht⟩
    exact Measure.isProbabilityMeasure_map (msn t).aemeasurable

private lemma step {A : Type} [MeasurableSpace A] {N : ℕ}
    (K : (i : Fin N) → Kernel (Hist A i) A) (hK : ∀ i, IsMarkovKernel (K i)) (t : ℕ) (ht : t<N)
    (F : Hist A (t+1) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂sequentialLaw K (t+1) ht) =
      ∫⁻ x, ∫⁻ y, F (snoc (x,y)) ∂K ⟨t,ht⟩ x ∂sequentialLaw K t ht.le := by
  have := prob K hK t ht.le
  have := hK ⟨t,ht⟩
  change (∫⁻ p, F p ∂((sequentialLaw K t _ ⊗ₘ K ⟨t,ht⟩).map snoc)) = _
  exact (lintegral_map hF (msn t)).trans (Measure.lintegral_compProd (hF.comp (msn t)))

private lemma coord_snoc {A B : Type} (g : B → A) {t : ℕ} (p : Hist B t) (o : B) :
    coordinates g (t+1) (snoc (p,o)) = snoc (coordinates g t p,g o) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [coordinates,snoc]

theorem integral {n N : ℕ} {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (S : AdaptiveScheme n N A) (f : A → B) (g : B → A) (hf : Measurable f) (hg : Measurable g)
    (hgf : Function.LeftInverse g f) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (t : ℕ) (ht : t≤N) (F : Hist A t → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (coordinates g t x) ∂sequentialLaw ((scheme S f g hf hg).round ρ) t ht) =
      ∫⁻ x, F x ∂sequentialLaw (S.round ρ) t ht := by
  induction t with
  | zero =>
    simp only [sequentialLaw]
    rw [lintegral_dirac',lintegral_dirac']
    · exact congrArg F (Subsingleton.elim _ _)
    · exact hF
    · exact hF.comp (measurable_coordinates hg 0)
  | succ t ih =>
    let R := scheme S f g hf hg
    let G (x : Hist A t) := ∫⁻ y, F (snoc (x,y)) ∂S.round ρ ⟨t,ht⟩ x
    have := S.round_markov ρ ⟨t,ht⟩
    have mG : Measurable G := (hF.comp (msn t)).lintegral_kernel_prod_right' (κ:=S.round ρ ⟨t,ht⟩)
    refine (step (R.round ρ) (R.round_markov ρ) t ht _ (hF.comp (measurable_coordinates hg _))).trans ?_
    rw [step (S.round ρ) (S.round_markov ρ) t ht F hF]
    refine Eq.trans ?_ (ih (Nat.le_of_succ_le ht) G mG)
    apply lintegral_congr
    intro x
    change (∫⁻ y, F (coordinates g _ (snoc (x,y))) ∂(R.round ρ ⟨t,ht⟩ x)) = _
    simp only [R,scheme,Kernel.map_apply _ hf,Kernel.comap_apply,coord_snoc]
    have m1 : Measurable (fun y => F (snoc (coordinates g t x,g y))) :=
      hF.comp ((msn t).comp (measurable_const.prodMk hg))
    rw [lintegral_map m1 hf]
    apply lintegral_congr
    intro a
    exact congrArg (fun z => F (snoc (coordinates g t x,z))) (hgf a)

theorem succeeds {n N : ℕ} {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (S : AdaptiveScheme n N A) (f : A → B) (g : B → A) (hf : Measurable f) (hg : Measurable g)
    (hgf : Function.LeftInverse g f) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (P : Hist A N → Prop) (δ : ℝ) (h : Succeeds S ρ P δ) :
    Succeeds (scheme S f g hf hg) ρ (fun x => P (coordinates g N x)) δ := by
  classical
  obtain ⟨E,me,ge,mass⟩ := h
  have mc := measurable_coordinates hg N
  refine ⟨coordinates g N ⁻¹' E,mc me,fun x hx => ge _ hx,?_⟩
  have hi : ((coordinates g N ⁻¹' E).indicator (1 : Hist B N → ℝ≥0∞)) =
      fun x => E.indicator (1 : Hist A N → ℝ≥0∞) (coordinates g N x) := by
    funext x
    by_cases hx : coordinates g N x ∈ E <;> simp [Set.indicator,hx]
  rw [← lintegral_indicator_one (mc me),hi]
  refine mass.trans_eq ?_
  rw [← lintegral_indicator_one me]
  exact (integral S f g hf hg hgf ρ N le_rfl _ (measurable_one.indicator me)).symm

/-- Two successive experiments may use different measurable outcome spaces.
This construction also covers an empty second alphabet, which forces zero rounds. -/
theorem two_experiments {n L M : ℕ} {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [Nonempty A] (S : AdaptiveScheme n L A) (T : ℕ → AdaptiveScheme n M B)
    (idx : Hist A L → ℕ) (mi : Measurable idx) :
    ∃ (O : Type) (_ : MeasurableSpace O) (R : AdaptiveScheme n (L+M) O)
      (first : Hist O (L+M) → Hist A L) (last : Hist O (L+M) → Hist B M),
      ∀ (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
        (P : Hist A L → Prop) (Q : ℕ → Hist B M → Prop) (α β : ℝ),
        0≤α → α≤1 → 0≤β → β<1 → Succeeds S ρ P α →
        (∀ x, P x → Succeeds (T (idx x)) ρ (Q (idx x)) β) →
        Succeeds R ρ (fun x => P (first x) ∧ Q (idx (first x)) (last x)) (α+β) := by
  classical
  by_cases hb : Nonempty B
  · let a₀ := Classical.choice (inferInstance : Nonempty A)
    let b₀ := Classical.choice hb
    let f (a : A) := (a,b₀)
    let g (b : B) := (a₀,b)
    have mf : Measurable f := measurable_id.prodMk measurable_const
    have mg : Measurable g := measurable_const.prodMk measurable_id
    let S' := scheme S f Prod.fst mf measurable_fst
    let T' (j : ℕ) := scheme (T j) g Prod.snd mg measurable_snd
    let key := idx ∘ coordinates (@Prod.fst A B) L
    obtain ⟨R,hR⟩ := adaptive_protocol_composition S' T' key (mi.comp (measurable_coordinates measurable_fst _))
    let first (x : Hist (A×B) (L+M)) := fun i : Fin L => (x (Fin.castAdd M i)).1
    let last (x : Hist (A×B) (L+M)) := fun j : Fin M => (x (Fin.natAdd L j)).2
    refine ⟨A×B,inferInstance,R,first,last,?_⟩
    intro ρ P Q α β hα hα1 hβ hβ1 hp hq
    apply hR ρ (fun h => P (coordinates Prod.fst L h)) (fun j h => Q j (coordinates Prod.snd M h))
      α β hα hα1 hβ hβ1.le
    · exact succeeds _ _ _ mf measurable_fst (fun _ => rfl) ρ _ _ hp
    · intro h hh
      exact succeeds _ _ _ mg measurable_snd (fun _ => rfl) ρ _ _ (hq _ hh)
  · have : IsEmpty B := not_nonempty_iff.mp hb
    have hzero : M = 0 := by
      by_contra h
      let j : Fin M := ⟨0,Nat.pos_of_ne_zero h⟩
      let μ := (T 0).round 0 j (fun k => (Fin.elim0 k))
      have hm := ((T 0).round_markov 0 j).isProbabilityMeasure (fun k => Fin.elim0 k)
      have bad : μ Set.univ = 1 := hm.measure_univ
      have hempty : (Set.univ : Set B) = ∅ := Set.ext fun z => isEmptyElim z
      simpa only [hempty,measure_empty,zero_ne_one] using bad
    subst M
    let empty : Hist B 0 := fun i => i.elim0
    refine ⟨A,inferInstance,S,id,fun _ => empty,?_⟩
    intro ρ P Q α β hα hα1 hβ hβ1 hp hq
    obtain ⟨E,me,ge,he⟩ := hp
    refine ⟨E,me,?_,(ENNReal.ofReal_le_ofReal (show 1-(α+β) ≤ 1-α by linarith)).trans he⟩
    intro x hx
    obtain ⟨E',me',ge',he'⟩ := hq x (ge x hx)
    have ne : E'.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty] at he'
      exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0<1-β))) he'
    obtain ⟨y,hy⟩ := ne
    exact ⟨ge x hx,(Subsingleton.elim y empty) ▸ ge' y hy⟩

end
end AgnGaussTomo.Relabel

namespace AgnGaussTomo
open Real

set_option maxHeartbeats 600000

/-- Combine a fixed-accuracy warm start with an accuracy-dependent refinement.
The universal constant is chosen before the number of modes, squeezing,
confidence, and requested accuracy. -/
theorem root_copy_budget (c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n K B M F : ℕ) (ε δ κ : ℝ),
      0 < ε → ε ≤ 1 → 0 < δ → δ < 1/2 →
      (K : ℝ) ≤ 5 * LL κ →
      (B : ℝ) ≤ 32768 * ((n+n : ℕ) : ℝ)^2 *
        log (exp 1 + (n+n : ℕ) + ((K : ℝ)+1)/(δ/2/2) + 20000) * 20000^2 →
      (M : ℝ) ≤ 32768 * ((n+n : ℕ) : ℝ)^2 *
        log (exp 1 + (n+n : ℕ) + 1/(δ/2/2) + 1/η) / η^2 →
      (F : ℝ) ≤ c * (n : ℝ)^2 / ε * log (1/(δ/2)) *
        log (exp 1 + n + 1/ε + 1/(δ/2))^c →
      ((B*K+M+F : ℕ) : ℝ) ≤ C * (n : ℝ)^2 * (LL κ * log (1/δ)^5 + 1/ε) *
        log (exp 1 + n + 1/ε + 1/δ + LL κ)^C := by
  let a := 20040 + 1/η
  let b := 32 * (32768 * 4 * (a+2) * 20000^2 * 5)
  let m := 32768 * 4 * (a+2) / η^2
  let f := c * 2 * (2:ℝ)^c
  let C := max (c+1) (b+m+f)
  have hC1 : c+1 ≤ C := le_max_left _ _
  have hC2 : b+m+f ≤ C := le_max_right _ _
  refine ⟨C,by linarith,?_⟩
  intro n K B M F ε δ κ hε hε1 hδ hδ1 hK hB hM hF
  let H := exp 1 + n + 1/ε + 1/δ + LL κ
  let L := log H
  let w := LL κ * log (1/δ)^5 + 1/ε
  have hn : 0 ≤ (n:ℝ) := by positivity
  have he := exp_pos (1:ℝ)
  have hLκ : 1 ≤ LL κ := le_max_left _ _
  have hu : 0 < 1/ε := by positivity
  have hv : 0 < 1/δ := by positivity
  have ht : 0 < 1/η := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hH : exp 1 ≤ H := by dsimp [H]; linarith
  have hH1 : 1 ≤ H := (one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hH
  have hL : 1 ≤ L := by simpa [L] using log_le_log he hH
  have hL0 : 0 ≤ L := by linarith
  have hQ : H ≤ H^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hH1) (show 0 ≤ H by linarith)]
  have hvH : 1/δ ≤ H := by dsimp [H]; linarith
  have hhead : exp 1 + ((n+n : ℕ) : ℝ) ≤ 2*H := by push_cast; dsimp [H]; linarith
  have htH : 1/η ≤ (1/η)*H^2 := by
    simpa using mul_le_mul_of_nonneg_left (hH1.trans hQ) ht.le
  have hg (x : ℝ) (hx : 0 < x) (hb : x ≤ a*H^2) : log x ≤ (a+2)*L := by
    have h := log_le_log hx hb
    rw [log_mul ha.ne' (by positivity : H^2 ≠ 0),log_pow H] at h
    have h' := mul_le_mul_of_nonneg_left hL ha.le
    dsimp [L] at *
    linarith only [h,h', log_le_self ha.le]
  have hKH : (K:ℝ)+1 ≤ 6*H := by dsimp [H]; linarith
  have hprod : ((K:ℝ)+1)/(δ/2/2) ≤ 24*H^2 := by
    rw [show ((K:ℝ)+1)/(δ/2/2) = 4*(((K:ℝ)+1)*(1/δ)) by ring]
    nlinarith only [mul_le_mul hKH hvH hv.le (by linarith : 0 ≤ 6*H)]
  have hlogB := hg (exp 1 + (n+n : ℕ) + ((K:ℝ)+1)/(δ/2/2) + 20000) (by positivity) (by
    dsimp [a]; linarith only [hhead,hprod,hQ,hH1,htH,ht])
  have hde : 1/(δ/2/2) = 4*(1/δ) := by ring
  have hlogM := hg (exp 1 + (n+n : ℕ) + 1/(δ/2/2) + 1/η) (by positivity) (by
    rw [hde]; dsimp [a]; linarith only [hhead,hvH,hQ,hH1,htH])
  have hδ2 : 2 ≤ 1/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hhalf : (1/2:ℝ) ≤ log (1/δ) :=
    (by linarith [log_two_gt_d9] : (1/2:ℝ) ≤ log 2).trans (log_le_log (by norm_num) hδ2)
  have hfifth : (1/32:ℝ) ≤ log (1/δ)^5 := by
    calc (1/32:ℝ) = (1/2:ℝ)^5 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ (by norm_num) hhalf 5
  have hwε : 1/ε ≤ w := by
    apply le_add_of_nonneg_left
    exact mul_nonneg (by linarith only [hLκ]) (by linarith only [hfifth])
  have hw1 : 1 ≤ w := ((le_div_iff₀ hε).mpr (by linarith)).trans hwε
  have hw0 : 0 ≤ w := by linarith
  have hwκ : LL κ ≤ 32*w := by
    dsimp [w]; linarith only [mul_le_mul_of_nonneg_left hfifth (show 0≤LL κ by linarith), hu]
  have hpow : L ≤ L^C := by
    simpa using rpow_le_rpow_of_exponent_le hL (by linarith : (1:ℝ) ≤ C)
  have hb : (B:ℝ)*K ≤ b * (n:ℝ)^2 * w * L^C := by
    calc (B:ℝ)*K ≤ (32768 * ((n+n : ℕ) : ℝ)^2 * ((a+2)*L) * 20000^2) * (5 * LL κ) := by
           apply mul_le_mul (hB.trans ?_) hK (by positivity) (by positivity)
           gcongr
         _ = (32768*4*(a+2)*20000^2*5) * (n:ℝ)^2 * LL κ * L := by push_cast; ring
         _ ≤ (32768*4*(a+2)*20000^2*5) * (n:ℝ)^2 * (32*w) * L^C := by gcongr
         _ = _ := by dsimp [b]; ring
  have hm : (M:ℝ) ≤ m * (n:ℝ)^2 * w * L^C := by
    calc (M:ℝ) ≤ 32768 * ((n+n : ℕ) : ℝ)^2 * ((a+2)*L) / η^2 := hM.trans (by gcongr)
         _ = m * (n:ℝ)^2 * 1 * L := by dsimp [m]; push_cast; ring
         _ ≤ _ := by dsimp [m]; gcongr
  have hs : 1/(δ/2) = 2*(1/δ) := by ring
  have hlogδ : log (1/(δ/2)) ≤ 2*L := by
    rw [hs,log_mul (by norm_num) hv.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) hδ2, log_le_log hv hvH, show L = log H from rfl]
  have harg : log (exp 1+n+1/ε+1/(δ/2)) ≤ 2*L := by
    rw [hs]
    calc _ ≤ log (2*H) := log_le_log (by positivity) (by dsimp [H]; linarith)
         _ = log 2 + L := log_mul (by norm_num) (by positivity)
         _ ≤ _ := by
           linarith only [log_le_log (by norm_num : (0:ℝ)<2) (hδ2.trans hvH), show L = log H from rfl]
  have harg0 : 0 ≤ log (exp 1+n+1/ε+1/(δ/2)) := by
    apply log_nonneg
    linarith [one_le_exp (by norm_num : (0:ℝ) ≤ 1), show 0 ≤ 1/(δ/2) by positivity]
  have hδ0 : 0 ≤ log (1/(δ/2)) := log_nonneg (by rw [hs]; linarith)
  have hfc : (F:ℝ) ≤ f * (n:ℝ)^2 * w * L^C := by
    calc (F:ℝ) ≤ c * (n:ℝ)^2 / ε * (2*L) * (2*L)^c := hF.trans (by gcongr)
         _ = f * (n:ℝ)^2 * (1/ε) * L^(c+1) := by
           rw [mul_rpow (by norm_num) hL0, rpow_add (by linarith : 0 < L), rpow_one]
           dsimp [f]; ring
         _ ≤ _ := by dsimp [f]; gcongr
  push_cast
  change (B:ℝ)*K+M+F ≤ C * n^2 * w * L^C
  calc _ ≤ (b+m+f) * (n:ℝ)^2 * w * L^C := by linarith only [hb,hm,hfc]
       _ ≤ _ := by gcongr

end AgnGaussTomo

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open QAlgorithms.Papers.Independent.Dependency50.P33 (rankOne)
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources Matrix AgnGaussTomo
open scoped ENNReal
namespace AgnGaussTomo.GlobalRefinement
noncomputable section
private lemma a_pure_gaussian (n : ℕ) : ∃ σ : State (Occupation (Fin n)), σ ∈ OptGaussTomo.bosePure n := by
  let V := (1/2:ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  obtain ⟨σ,h,p⟩ := pure_covariance_realization V (PosDef.one.smul (by norm_num)) (by
    dsimp only; simp [V,smul_smul]; norm_num)
  exact ⟨σ,⟨_,_,h⟩,p⟩

private lemma zero_mode_eq (σ τ : State (Occupation (Fin 0))) :
    σ.coefficients = τ.coefficients := by
  have huniq : ∀ u v : Occupation (Fin 0), u = v := fun u v => funext fun i => i.elim0
  have hval : ∀ (τ : State (Occupation (Fin 0))) (u v : Occupation (Fin 0)),
      τ.coefficients u v = 1 := by
    intro τ u v
    have hd := τ.density
    rw [huniq v u]
    have him : (τ.coefficients u u).im = 0 := by
      classical
      have h := (hd.2.1 {u} (fun _ => 1)).1
      simpa using h
    have hre : (τ.coefficients u u).re = 1 := by
      have h := hd.2.2.2
      rw [tsum_eq_single u (fun i hi => absurd (huniq i u) hi)] at h
      exact h
    exact Complex.ext (by simp [hre]) (by simp [him])
  ext i j
  rw [hval σ i j,hval τ i j]


private def emptyScheme (n : ℕ) : AdaptiveScheme n 0 Unit where
  povm i := i.elim0
  round _ i := i.elim0
  round_markov _ i := i.elim0
  round_born _ _ i := i.elim0

end
end AgnGaussTomo.GlobalRefinement
open AgnGaussTomo.GlobalRefinement

theorem solution : ∃ optBar : ℝ, 0 < optBar ∧ optBar < 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε δ κ : ℝ), 0 < ε → 0 < δ → δ < 1 / 2 → 1 ≤ κ →
      ∃ (N : ℕ) (O : Type) (_ : MeasurableSpace O) (S : BosonicLearn.AdaptiveScheme n N O)
        (est : (Fin N → O) → State (Occupation (Fin n))),
        (N : ℝ) ≤ C * (n : ℝ) ^ 2 * (LL κ * Real.log (1 / δ) ^ 5 + 1 / ε) *
          Real.log (Real.exp 1 + n + 1 / ε + 1 / δ + LL κ) ^ C ∧
        (∀ x, est x ∈ OptGaussTomo.bosePure n) ∧
        ∀ (ρ ψ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
          (V : OscillatorCovariance (Fin n)) (opt : ℝ),
          ψ ∈ OptGaussTomo.bosePure n → GaussianAt ψ.coefficients m V → opNorm V⁻¹ ≤ κ →
          infid ρ.coefficients ψ.coefficients ≤ opt → opt ≤ optBar →
          Succeeds S ρ.coefficients
            (fun x => infid ρ.coefficients (est x).coefficients ≤ opt + ε) δ := by
  classical
  obtain ⟨γ,hγ,c,hc,refinement⟩ := proposition_3_15
  let t := min (1/1000000:ℝ) (γ/100000)
  have ht : 0<t := lt_min (by norm_num) (by positivity)
  have ht0 : t ≤ 1/1000000 := min_le_left _ _
  have htγ : t ≤ γ/100000 := min_le_right _ _
  obtain ⟨C,hC,counts⟩ := root_copy_budget c t hc ht
  refine ⟨t^2,by positivity,by nlinarith only [ht,ht0,mul_nonneg ht.le (sub_nonneg.mpr ht0)],C,hC,?_⟩
  intro n ε δ κ hε hδ hδ1 hκ
  by_cases trivial : n=0 ∨ 1≤ε
  · obtain ⟨σ,pσ⟩ := a_pure_gaussian n
    have hLL : 0≤LL κ := (show (0:ℝ)≤1 by norm_num).trans (le_max_left _ _)
    have hD : 0≤Real.log (1/δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    have hH : 0≤Real.log (Real.exp 1+n+1/ε+1/δ+LL κ) := by
      apply Real.log_nonneg
      linarith only [Real.add_one_le_exp 1,Nat.cast_nonneg (α:=ℝ) n,one_div_pos.mpr hε,one_div_pos.mpr hδ,hLL]
    refine ⟨0,Unit,inferInstance,emptyScheme n,fun _ => σ,?_,fun _ => pσ,?_⟩
    · simp only [Nat.cast_zero]; positivity
    intro ρ ψ m V opt pψ _ _ ho _
    have hr := pure_reference_infidelity_estimates ρ ψ pψ.2
    have hh : infid ρ.coefficients σ.coefficients ≤ opt+ε := by
      rcases trivial with rfl | he
      · rw [zero_mode_eq σ ψ]
        linarith only [ho,hε]
      · exact (pure_reference_infidelity_estimates ρ σ pσ.2).2.1.trans (by linarith only [hr.1,ho,he])
    refine ⟨Set.univ,MeasurableSet.univ,fun _ _ => hh,?_⟩
    simpa [transcriptLaw,sequentialLaw] using (ENNReal.ofReal_le_one.mpr (show 1-δ ≤ 1 by linarith))
  have hn : 1≤n := by omega
  have hε1 : ε<1 := lt_of_not_ge (fun h => trivial (Or.inr h))
  let d := δ/2
  have hd : 0<d := by dsimp [d]; positivity
  have hd1 : d<1/2 := by dsimp [d]; linarith
  obtain ⟨K,B,M,S,idx,centers,hK,hB,hM,hS,mi,pcent,success⟩ :=
    indexed_pure_warm_start n hn κ d t hκ hd (by linarith) ht (by linarith only [ht0])
  obtain ⟨F,Y,mY,S₀,est₀,hF,pout,hvac⟩ := refinement n ε d hε hε1 hd hd1
  choose T output poutput transfer using fun j => pure_gaussian_continuation (centers j) (pcent j) S₀ est₀ pout
  obtain ⟨O,mO,R,first,last,join⟩ := Relabel.two_experiments S T idx mi
  refine ⟨B*K+M+F,O,mO,R,fun x => output (idx (first x)) (last x),?_,fun _ => poutput _ _,?_⟩
  · exact counts n K B M F ε δ κ hε hε1.le hδ hδ1 hK hB hM hF
  intro ρ ψ m V opt pψ hg hinv ho hsmall
  have htr : traceDist ρ.coefficients ψ.coefficients ≤ ENNReal.ofReal t := by
    obtain ⟨u,hu,he⟩ := pψ.2
    rw [he] at ho ⊢
    have h := trace_dist_pure_reference ρ u hu
    exact h.trans (ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt ho).trans ((Real.sqrt_le_iff).mpr ⟨ht.le,hsmall⟩)))
  have hclose := success ρ ψ m V t pψ hg hinv htr ht.le (by linarith only [ht0]) (by linarith only [ht0])
  have lower : BddBelow (Set.range (fun π : OptGaussTomo.bosePure n => infid ρ.coefficients π.val.coefficients)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨π,rfl⟩
    exact (pure_reference_infidelity_estimates ρ π.val π.property.2).1
  have hopt : optG ρ ≤ opt := (ciInf_le lower (⟨ψ,pψ⟩ : OptGaussTomo.bosePure n)).trans ho
  let P (x : Fin (B*K+M) → (Fin n ⊕ Fin n → ℝ) × ℝ) :=
    traceDist ρ.coefficients (centers (idx x)).coefficients ≤ ENNReal.ofReal (1801*t+6750*t)
  let Q (j : ℕ) (x : Fin F → Y) := infid ρ.coefficients (output j x).coefficients ≤ optG ρ+ε
  have H := join ρ.coefficients P Q d d hd.le (by linarith) hd.le (by linarith) hclose
    (fun x hx => transfer (idx x) γ ε d hvac ρ (hx.trans (ENNReal.ofReal_le_ofReal (by linarith only [htγ,hγ]))))
  have heq : d+d=δ := by dsimp [d]; ring
  rw [heq] at H
  obtain ⟨E,me,good,mass⟩ := H
  exact ⟨E,me,fun x hx => (good x hx).2.trans (add_le_add_left hopt ε),mass⟩
