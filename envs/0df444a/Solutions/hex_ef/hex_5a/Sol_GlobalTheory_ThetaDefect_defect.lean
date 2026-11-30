-- Prove2me | solution 1 for GlobalTheory.ThetaDefect.defect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:14.876261+00:00
-- url     : https://prove2.me/submissions/bd726469-6067-400e-b34f-1816f827d184

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_db.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorHolomorphicSolution
import Theorems.hex_fd.hex_13.Thm_GlobalTheory_ThetaDefect_const_of_int
import Theorems.hex_d8.hex_92.Thm_GlobalTheory_ThetaDefect_exp_eq_exp_int
import Theorems.hex_d3.hex_dc.Thm_GlobalTheory_ThetaDefect_transl_transl
import Theorems.hex_fc.hex_04.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SiegelReframe_thetaExp_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaDefect
namespace GlobalTheory.ThetaDefect
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ j : Fl g → Pt E g → ℂ, IsFactor B τ (stdLat g) j → InducesPolarisation B τ (stdLat g) j → IsOpen U → Convex ℝ U → U.Nonempty → U ⊆ B → ∀ G : Fl g → Pt E g → ℂ, (∀ l ∈ stdLat g, DifferentiableOn ℂ (G l) (cov U g) ∧ ∀ P ∈ cov U g, j l P = Complex.exp (2 * π * Complex.I * (thetaExp (τ P.1) l P.2 + G l P))) → ∃ c : Fl g → Fl g → ℤ, (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, c l l' = c l' l) ∧ (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ l'' ∈ stdLat g, c l l' + c (l + l') l'' = c l (l' + l'') + c l' l'') ∧ ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g, G (l + l') P = G l (transl τ l' P) + G l' P + c l l' := by
  intro g E _ _ B U τ hτ j hj hpol hUo hUc hUne hUB G hG
  have hint : ∀ l ∈ stdLat g, ∀ i, ∃ k : ℤ, l i = k := by
    intro l hl i
    obtain ⟨k, hk⟩ := ((Pi.basisFun ℝ (Fin g ⊕ Fin g)).mem_span_iff_repr_mem ℤ l).1 hl i
    exact ⟨k, by simpa using hk.symm⟩
  have hsint : ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g,
      ∃ k : ℤ, (∑ i, (l (Sum.inl i) : ℂ) * (l' (Sum.inr i) : ℂ)) = k := by
    intro l hl l' hl'
    choose a ha using hint l hl
    choose a' ha' using hint l' hl'
    exact ⟨∑ i, a (Sum.inl i) * a' (Sum.inr i), by simp [ha, ha']⟩
  have hcovU : cov U g ⊆ cov B g := fun P hP => ⟨hUB hP.1, trivial⟩
  have hmaps : ∀ x : Fl g, Set.MapsTo (transl τ x) (cov U g) (cov U g) :=
    fun x P hP => ⟨hP.1, trivial⟩
  have hτc : ∀ i k, ContinuousOn (fun P : Pt E g => τ P.1 i k) (cov U g) := fun i k =>
    ((hτ.2.1 i k).continuousOn.mono hUB).comp continuousOn_fst (fun P hP => hP.1)
  have hper : ∀ x : Fl g, ContinuousOn (fun P : Pt E g => per (τ P.1) x) (cov U g) := by
    intro x
    refine continuousOn_pi.2 fun i => ?_
    simp only [per, Matrix.vecMul, dotProduct, Pi.add_apply]
    exact (continuousOn_finset_sum _ fun k _ => continuousOn_const.mul (hτc k i)).add
      continuousOn_const
  have htc : ∀ x : Fl g, ContinuousOn (transl τ x) (cov U g) := fun x =>
    continuousOn_fst.prodMk (continuousOn_snd.add (hper x))
  have hpre : IsPreconnected (cov U g) := (hUc.prod convex_univ).isPreconnected
  obtain ⟨b₀, hb₀⟩ := hUne
  have hP₀ : ((b₀, 0) : Pt E g) ∈ cov U g := ⟨hb₀, trivial⟩

  have ha : ∀ l l' : Fl g, ∃ k : ℤ, l ∈ stdLat g → l' ∈ stdLat g → ∀ P ∈ cov U g,
      G (l + l') P = G l (transl τ l' P) + G l' P + k := by
    intro l l'
    by_cases hl : l ∈ stdLat g
    swap
    · exact ⟨0, fun h => absurd h hl⟩
    by_cases hl' : l' ∈ stdLat g
    swap
    · exact ⟨0, fun _ h => absurd h hl'⟩
    obtain ⟨s, hs⟩ := hsint l hl l' hl'
    have hFint : ∀ P ∈ cov U g, ∃ k : ℤ,
        (fun P => G (l + l') P - G l (transl τ l' P) - G l' P + s) P = k := by
      intro P hP
      have e := hj.2 l hl l' hl' P (hcovU hP)
      rw [(hG _ (add_mem hl hl')).2 P hP, (hG l hl).2 _ (hmaps l' hP), (hG l' hl').2 P hP,
        ← Complex.exp_add, ← mul_add] at e
      obtain ⟨k, hk⟩ := exp_eq_exp_int e
      have th : thetaExp (τ P.1) (l + l') P.2 = thetaExp (τ (transl τ l' P).1) l (transl τ l' P).2
          + thetaExp (τ P.1) l' P.2 + ∑ i, (l (Sum.inl i) : ℂ) * (l' (Sum.inr i) : ℂ) :=
        thetaExp_add (hτ.2.2 P.1 (hUB hP.1)).1 l l' P.2
      exact ⟨k, by simp only; linear_combination hk - th - hs⟩
    have hFc : ContinuousOn (fun P => G (l + l') P - G l (transl τ l' P) - G l' P + s)
        (cov U g) :=
      ((((hG _ (add_mem hl hl')).1.continuousOn).sub
        ((hG l hl).1.continuousOn.comp (htc l') (hmaps l'))).sub
        (hG l' hl').1.continuousOn).add continuousOn_const
    obtain ⟨k₀, hk₀⟩ := hFint _ hP₀
    refine ⟨k₀ - s, fun _ _ P hP => ?_⟩
    have := const_of_int hpre hFc hFint hP hP₀
    simp only at this hk₀
    push_cast
    linear_combination this + hk₀
  choose c hc using ha
  refine ⟨c, ?_, ?_, fun l hl l' hl' P hP => hc l l' hl hl' P hP⟩
  ·
    intro l hl l' hl'
    obtain ⟨f, hf1, hf2⟩ := hpol b₀ (hUB hb₀)
    have hsym := (hτ.2.2 b₀ (hUB hb₀)).1
    have hk : ∀ m ∈ stdLat g, ∀ z, f m z = thetaExp (τ b₀) m z + G m (b₀, z) +
        (f m 0 - thetaExp (τ b₀) m 0 - G m (b₀, 0)) := by
      intro m hm z
      have hcont : ContinuousOn (fun z => f m z - thetaExp (τ b₀) m z - G m (b₀, z))
          Set.univ :=
        (((hf1 m hm).1.continuous.continuousOn).sub
          (Continuous.continuousOn (by unfold thetaExp dotProduct; fun_prop))).sub
          ((hG m hm).1.continuousOn.comp (Continuous.continuousOn (by fun_prop))
            (fun z _ => ⟨hb₀, trivial⟩))
      have hint' : ∀ z ∈ (Set.univ : Set (Fin g → ℂ)), ∃ k : ℤ,
          (fun z => f m z - thetaExp (τ b₀) m z - G m (b₀, z)) z = k := by
        intro z _
        have e := (hf1 m hm).2 z
        rw [(hG m hm).2 (b₀, z) ⟨hb₀, trivial⟩] at e
        dsimp only at e
        obtain ⟨k, hk⟩ := exp_eq_exp_int e.symm
        exact ⟨k, by simp only; linear_combination hk⟩
      have := const_of_int isPreconnected_univ hcont hint' (Set.mem_univ z) (Set.mem_univ 0)
      beta_reduce at this
      linear_combination this
    have p := hf2 l hl l' hl' 0
    have k1 := hk l hl (0 + per (τ b₀) l')
    have k2 := hk l' hl' 0
    have k3 := hk l' hl' (0 + per (τ b₀) l)
    have k4 := hk l hl 0
    have th1 := thetaExp_add hsym l l' 0
    have th2 := thetaExp_add hsym l' l 0
    rw [add_comm l' l] at th2
    have e5 : G (l + l') (b₀, 0) = G l (b₀, 0 + per (τ b₀) l') + G l' (b₀, 0) + c l l' :=
      hc l l' hl hl' _ hP₀
    have e6 : G (l' + l) (b₀, 0) = G l' (b₀, 0 + per (τ b₀) l) + G l (b₀, 0) + c l' l :=
      hc l' l hl' hl _ hP₀
    rw [add_comm l' l] at e6
    have e3 : (riem l l' : ℂ) = ∑ i, (l' (Sum.inl i) : ℂ) * (l (Sum.inr i) : ℂ) -
        ∑ i, (l (Sum.inl i) : ℂ) * (l' (Sum.inr i) : ℂ) := by
      simp [riem, mul_comm]
    have : (c l l' : ℂ) = c l' l := by
      linear_combination -(p - k1 - k2 + k3 + k4 + th1 - th2 + e3 + e5 - e6)
    exact_mod_cast this
  ·
    intro l hl l' hl' l'' hl''
    have e1 := hc (l + l') l'' (add_mem hl hl') hl'' _ hP₀
    have e2 := hc l l' hl hl' _ (hmaps l'' hP₀)
    have e3 := hc l (l' + l'') hl (add_mem hl' hl'') _ hP₀
    have e4 := hc l' l'' hl' hl'' _ hP₀
    rw [add_assoc] at e1
    rw [transl_transl] at e2
    have : ((c l l' + c (l + l') l'' : ℤ) : ℂ) = ((c l (l' + l'') + c l' l'' : ℤ) : ℂ) := by
      push_cast
      linear_combination e3 + e4 - e1 - e2
    exact_mod_cast this
end GlobalTheory.ThetaDefect
