-- Prove2me | solution 1 for RobustAgentsCausal.policy_oracle_identifies_query
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:22:23.84014+00:00
-- url     : https://prove2.me/submissions/071f687b-2f71-408d-816f-0a8fc00f6b1e

import Mathlib
import Definitions.hex_bf.hex_9f.Def_RobustAgentsCausal_Basic

open MeasureTheory

namespace RobustAgentsCausal

theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (hk : ∀ i, 0 < k i) {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (paD paU : Finset ι) :
    ∃ F : UParam k A paU → Oracle k A → Finset ι → Cfg k → (LocalInt k → ℝ) → A × A × ℝ,
      ∀ pa : ι → Finset ι, IsAcyclic pa →
        ∀ᵐ θ : CPDParam k pa × UParam k A paU, ValidParam pa θ.1 →
          DomainDependent pa paD (utilOf paU θ.2) →
          ∀ O : Oracle k A, IsOptimalOracle paD (cpdOf pa θ.1) (utilOf paU θ.2) O →
            ∀ S ⊆ paD, Disjoint S paU → ∀ (c₀ : Cfg k) (w : LocalInt k → ℝ), IsMixture w →
              (F θ.2 O S c₀ w).1 ≠ (F θ.2 O S c₀ w).2.1 ∧
              (F θ.2 O S c₀ w).2.2 =
                ctxUtil (mixJoint (cpdOf pa θ.1) w) (utilOf paU θ.2) S c₀ (F θ.2 O S c₀ w).1 -
                  ctxUtil (mixJoint (cpdOf pa θ.1) w) (utilOf paU θ.2) S c₀ (F θ.2 O S c₀ w).2.1 := by
  classical
  have contextOptimal (S : Finset ι) (μ : Cfg k → ℝ) (u : A → Cfg k → ℝ)
      (π : Cfg k → A → ℝ) (hp : IsOptimal S μ u π) (c : Cfg k) (a : A) :
      ctxUtil μ u S c a ≤ ∑ d, π c d * ctxUtil μ u S c d := by
    let B := Finset.univ.filter (fun x : Cfg k => AgreeOn S c x)
    let ρ := fun x d => if x ∈ B then (if d = a then (1:ℝ) else 0) else π x d
    have member (x : Cfg k) : x ∈ B ↔ AgreeOn S c x := by simp [B]
    have pol : IsPolicy S ρ := by
      refine ⟨?_, ?_, ?_⟩
      · intro x d; dsimp [ρ]; split_ifs <;> first | positivity | exact hp.1.1 _ _
      · intro x; by_cases hx : x ∈ B <;> simp [ρ,hx,hp.1.2.1]
      · intro x y hxy
        have eq : x ∈ B ↔ y ∈ B := by
          rw [member,member]
          exact ⟨fun h i hi => (h i hi).trans (hxy i hi),
            fun h i hi => (h i hi).trans (hxy i hi).symm⟩
        by_cases hx : x ∈ B
        · simp [ρ,hx,eq.mp hx]
        · have hy : y ∉ B := fun hy => hx (eq.mpr hy)
          simpa [ρ,hx,hy] using hp.1.2.2 x y hxy
    have hm := hp.2 ρ pol
    have decomp : expUtil μ u ρ - expUtil μ u π =
        ctxUtil μ u S c a - ∑ d, π c d * ctxUtil μ u S c d := by
      unfold expUtil ctxUtil
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := B), ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ B
      · have he := hp.1.2.2 c x (member x |>.mp hx)
        simp [ρ,hx,member x |>.mp hx,he,mul_left_comm]
      · have hx' : ¬ AgreeOn S c x := fun h => hx ((member x).mpr h)
        simp [ρ,hx,hx']
    linarith
  have support (S : Finset ι) (μ : Cfg k → ℝ) (u : A → Cfg k → ℝ)
      (π : Cfg k → A → ℝ) (hp : IsOptimal S μ u π) (c : Cfg k) (d : A) (hd : 0 < π c d) :
      ∀ e, ctxUtil μ u S c e ≤ ctxUtil μ u S c d := by
    let V := ctxUtil μ u S c
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ V Finset.univ_nonempty
    have hmax (e : A) := ha e (Finset.mem_univ e)
    intro e
    change V e ≤ V d
    by_contra! h
    have pos : 0 < ∑ b, π c b * (V a - V b) := Finset.sum_pos'
      (fun b _ => mul_nonneg (hp.1.1 _ _) (sub_nonneg.mpr (hmax b)))
      ⟨d,Finset.mem_univ d,mul_pos hd (sub_pos.mpr (h.trans_le (hmax e)))⟩
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp.1.2.1,one_mul] at pos
    exact (not_lt_of_ge (contextOptimal S μ u π hp c a)) (sub_pos.mp pos)
  have hard (P : (i : ι) → Cfg k → Fin (k i) → ℝ) (norm : ∀ i c, ∑ v, P i c v = 1)
      (x c : Cfg k) : localJoint P (fun i _ => x i) c = if c = x then 1 else 0 := by
    classical
    unfold localJoint
    by_cases h : c = x
    · subst c
      simp [localCPD,norm]
    · rw [if_neg h]
      obtain ⟨j,hj⟩ : ∃ i, c i ≠ x i := Function.ne_iff.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [localCPD,Ne.symm hj]
  have affine (P : (i : ι) → Cfg k → Fin (k i) → ℝ) (w z : LocalInt k → ℝ)
      (u : A → Cfg k → ℝ) (S : Finset ι) (c : Cfg k) (d : A) (q : ℝ) :
      ctxUtil (mixJoint P (fun f => q*w f + (1-q)*z f)) u S c d =
      q*ctxUtil (mixJoint P w) u S c d + (1-q)*ctxUtil (mixJoint P z) u S c d := by
    have mix (x : Cfg k) : mixJoint P (fun f => q*w f + (1-q)*z f) x =
        q*mixJoint P w x + (1-q)*mixJoint P z x := by
      simp [mixJoint, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [ctxUtil,mix,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  have crossing (q b t : ℝ) (hq : 0 < q) (h : q*t + (1-q)*b = 0) :
      t = -((1-q)*b)/q := by
    apply (eq_div_iff hq.ne').2
    linarith [mul_comm q t]
  let fits := fun (u : UParam k A paU) (O : Oracle k A) (S : Finset ι) (c : Cfg k)
      (w : LocalInt k → ℝ) (r : A × A × ℝ) =>
    r.1 ≠ r.2.1 ∧ ∀ (pa : ι → Finset ι) (p : CPDParam k pa), IsAcyclic pa →
      ValidParam pa p → DomainDependent pa paD (utilOf paU u) →
      IsOptimalOracle paD (cpdOf pa p) (utilOf paU u) O →
      r.2.2 = ctxUtil (mixJoint (cpdOf pa p) w) (utilOf paU u) S c r.1 -
        ctxUtil (mixJoint (cpdOf pa p) w) (utilOf paU u) S c r.2.1
  refine ⟨fun u O S c w => if h : ∃ r, fits u O S c w r then h.choose else
    (Classical.arbitrary A, Classical.arbitrary A, 0), ?_⟩
  intro pa ha
  filter_upwards [] with θ
  intro hv hd O ho S hS hs c w hw
  split
  · rename_i h
    exact ⟨h.choose_spec.1, h.choose_spec.2 pa θ.1 ha hv hd ho⟩
  · rename_i hn
    exfalso
    apply hn
    let u := utilOf paU θ.2
    have supported {π : Cfg k → A → ℝ} (hπ : IsPolicy S π) : ∃ b, 0 < π c b := by
      by_contra! hh
      have := Finset.sum_nonpos (s := Finset.univ) (fun b _ => hh b)
      linarith [hπ.2.1 c]
    obtain ⟨b,hb⟩ := supported (ho S hS w hw).1
    have defeats : ∃ y e, u b y < u e y := by
      by_contra! best
      obtain ⟨P,P',hP,hP',hh⟩ := hd
      let π := fun (_ : Cfg k) (a : A) => if a = b then (1 : ℝ) else 0
      have opt (Q) (hQ : IsCPD pa Q) : IsOptimal paD (jointProb Q) u π := by
        refine ⟨⟨fun _ _ => by dsimp [π]; split <;> norm_num, fun _ => by simp [π],
          fun _ _ _ => rfl⟩, ?_⟩
        intro ρ hρ
        rw [add_zero]
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => (hQ i).1 _ _)
        calc
          _ ≤ ∑ a, ρ y a * u b y := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (best y a) (hρ.1 y a)
          _ = _ := by simp [π, ← Finset.sum_mul, hρ.2.1]
      exact hh π (opt P hP) (opt P' hP')
    obtain ⟨y,e,he⟩ := defeats
    let x : Cfg k := fun i => if i ∈ S then c i else y i
    have hx : AgreeOn S c x := fun i hi => by simp [x,hi]
    have ux (a : A) : u a x = u a y := by
      apply congrArg (θ.2 a)
      funext j
      simp [x,Finset.disjoint_right.mp hs j.property]
    let z := fun f : LocalInt k => if f = (fun i _ => x i) then (1:ℝ) else 0
    have hz : IsMixture z := ⟨fun f => by dsimp [z]; split <;> norm_num, by simp [z]⟩
    have below (j n : ℕ) (h : j+1 < n) : j < n-1 := by omega
    have row (n : ℕ) (hn : 0 < n) (g : Fin (n-1) → ℝ) :
        (∑ v : Fin n, if h : v.val + 1 < n then g ⟨v.val, below _ _ h⟩ else 1 - ∑ j, g j) = 1 := by
      cases n with
      | zero => omega
      | succ n =>
        rw [Fin.sum_univ_castSucc]
        simp
    let Model := (p : ι → Finset ι) × CPDParam k p
    let P := fun m : Model => cpdOf m.1 m.2
    let T := fun m : Model => ctxUtil (mixJoint (P m) w) u S c
    have hardScore (m : Model) (a : A) : ctxUtil (mixJoint (P m) z) u S c a = u a x := by
      have norm (i : ι) (v : Cfg k) : ∑ j, P m i v j = 1 := row (k i) (hk i) _
      simp [ctxUtil,mixJoint,z,hard _ norm,hx]
    let valid := fun m : Model => IsOptimalOracle paD (P m) u O
    let G := fun (m : Model) (q : ℝ) (a : A) => q * T m a + (1-q)*u a x
    let K := fun a : A => {q : ℝ | ∀ m, valid m → ∀ d, G m q d ≤ G m q a}
    have closed (a : A) : IsClosed (K a) := by
      dsimp only [K]
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun d =>
        isClosed_le (by dsimp [G]; fun_prop) (by dsimp [G]; fun_prop)
    have cover (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) : ∃ a, q ∈ K a := by
      let v := fun f => q*w f + (1-q)*z f
      have hm : IsMixture v := by
        refine ⟨fun f => add_nonneg (mul_nonneg hq.1 (hw.1 f))
          (mul_nonneg (sub_nonneg.mpr hq.2) (hz.1 f)), ?_⟩
        simp [v,Finset.sum_add_distrib,← Finset.mul_sum,hw.2,hz.2]
      obtain ⟨a,ha'⟩ := supported (ho S hS v hm).1
      refine ⟨a, fun m hm' d => ?_⟩
      simpa only [G,T,v,affine,hardScore] using
        support S _ u _ (hm' S hS v hm) c a ha' d
    have one : (1:ℝ) ∈ K b := by
      intro m hm d
      simpa [G,T] using support S _ u _ (hm S hS w hw) c b hb d
    have zero : (0:ℝ) ∉ K b := by
      intro h
      have h' := h (⟨pa,θ.1⟩ : Model) ho e
      simp [G,ux] at h'
      linarith
    let V := ⋃ j : {a : A // a ≠ b}, K j.val
    have cc : Set.Icc (0:ℝ) 1 ⊆ K b ∪ V := by
      intro q hq
      obtain ⟨a,ha'⟩ := cover q hq
      by_cases h : a = b
      · exact Or.inl (h ▸ ha')
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨a,h⟩,ha'⟩)
    have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    obtain ⟨q,hq,hbq,hvq⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_Icc (a := (0:ℝ)) (b := 1)) _ _ (closed b)
      (isClosed_iUnion_of_finite fun j : {a : A // a ≠ b} => closed j.val) cc
      ⟨1,⟨zero_le_one,le_rfl⟩,one⟩ ⟨0,h0,(cc h0).resolve_left zero⟩
    obtain ⟨⟨a,hab⟩,haq⟩ := Set.mem_iUnion.mp hvq
    have hpos : 0 < q := lt_of_le_of_ne hq.1 (fun h => zero (h.symm ▸ hbq))
    refine ⟨(a,b,-((1-q)*(u a x - u b x))/q), hab, ?_⟩
    intro p par _ _ _ hor
    let m : Model := ⟨p,par⟩
    have eq := le_antisymm (hbq m hor a) (haq m hor b)
    change -((1-q)*(u a x - u b x))/q = T m a - T m b
    apply Eq.symm
    apply crossing _ _ _ hpos
    dsimp only [G] at eq
    linarith only [eq]

end RobustAgentsCausal
