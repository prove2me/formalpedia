-- Prove2me | solution 1 for ArapostathisAC.VanishingDiscount.Supplement.theorem_7_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:00.023159+00:00
-- url     : https://prove2.me/submissions/b7b99411-e50e-47a1-90d8-2ade943dcb6a

import Mathlib
import Definitions.hex_44.hex_6e.Def_ArapostathisAC_VanishingDiscount_Supplement_Separated

open Filter Topology
open scoped ENNReal

open ArapostathisAC
open ArapostathisAC.VanishingDiscount
open ArapostathisAC.VanishingDiscount.Supplement

/-- Theorem 7.1 (p. 328). For the (DC′) problem of a partially observable model with countable
hidden and observation spaces, compact metric action space and Assumption 7.1, and every
`0 < β < 1`: `J*_β` is concave on the belief simplex `Δ`; it satisfies the DCOE (7.15)
`J*_β(ψ) = min_{a ∈ A} {c̃(ψ, a) + β ∑_y V(y, ψ, a) J*_β(T(y, ψ, a))}`, the minimum being attained;
and every nonrandomized separated stationary policy attaining the minimum in (7.15) at every
belief is optimal. -/
theorem solution {X Y A : Type*} [Countable X] [Countable Y] [MetricSpace A]
    [CompactSpace A] [Nonempty A]
    (M : POModel X Y A) (β : ℝ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ (ψ₁ ψ₂ ψ : Belief X) (t : ℝ≥0∞), t ≤ 1 →
      (∀ x, ψ.1 x = t * ψ₁.1 x + (1 - t) * ψ₂.1 x) →
      t * sepDiscValue M β ψ₁ + (1 - t) * sepDiscValue M β ψ₂ ≤ sepDiscValue M β ψ) ∧
    (∀ ψ : Belief X, (∃ a : A, sepDiscValue M β ψ = dcoeTerm M β ψ a) ∧
      ∀ a : A, sepDiscValue M β ψ ≤ dcoeTerm M β ψ a) ∧
    (∀ f : Belief X → A, (∀ ψ a, dcoeTerm M β ψ (f ψ) ≤ dcoeTerm M β ψ a) →
      ∀ ψ, sepDiscCost M (fun _ ψ' => f ψ') β ψ = sepDiscValue M β ψ) := by
        have hβ0 : (0:ℝ) ≤ β := hβ.1.le
        have hPle : ∀ x' a p, M.P x' a p ≤ 1 := fun x' a p =>
          (ENNReal.le_tsum p).trans (M.P_sum x' a).le
        obtain ⟨u, hu0, hu1⟩ : ∃ u : List Y → (List Y → A) → (X → ℝ≥0∞) → X → ℝ≥0∞,
            (∀ σ μ, u [] σ μ = μ) ∧ ∀ y l σ μ, u (y :: l) σ μ =
              u l (fun l' => σ (y :: l')) (fun x => ∑' x', M.P x' (σ []) (x, y) * μ x') :=
          ⟨fun l => List.rec (motive := fun _ => (List Y → A) → (X → ℝ≥0∞) → X → ℝ≥0∞)
            (fun _ μ => μ) (fun y _ ih σ μ => ih (fun l' => σ (y :: l'))
              (fun x => ∑' x', M.P x' (σ []) (x, y) * μ x')) l,
            fun _ _ => rfl, fun _ _ _ _ => rfl⟩
        have huF : ∀ l y σ μ x, u (l ++ [y]) σ μ x = ∑' x', M.P x' (σ l) (x, y) * u l σ μ x' := by
          intro l
          induction l with
          | nil => intro y σ μ x; simp only [List.nil_append, hu1, hu0]
          | cons z l ih => intro y σ μ x; rw [List.cons_append, hu1, hu1, ih]
        obtain ⟨Jw, hJw⟩ : ∃ Jw : (ℕ → ℝ≥0∞) → (List Y → A) → (X → ℝ≥0∞) → ℝ≥0∞, ∀ w σ μ,
            Jw w σ μ = ∑' l : List Y, w l.length * ∑' x, u l σ μ x * ENNReal.ofReal (M.c x (σ l)) :=
          ⟨_, fun _ _ _ => rfl⟩
        have hsplit : ∀ F : List Y → ℝ≥0∞, ∑' l, F l = F [] + ∑' y, ∑' l, F (y :: l) := by
          intro F
          rw [ENNReal.tsum_eq_add_tsum_ite (f := F) ([] : List Y), ← ENNReal.tsum_prod (f := fun y l => F (y :: l))]
          congr 1
          have hinj : Function.Injective (fun p : Y × List Y => p.1 :: p.2) := by
            rintro ⟨a, l⟩ ⟨b, l'⟩ h
            simp only [List.cons.injEq] at h
            rw [h.1, h.2]
          refine Eq.trans (Function.Injective.tsum_eq hinj ?_).symm (tsum_congr fun p => ?_)
          · intro l hl
            cases l with
            | nil => exact absurd (if_pos rfl) hl
            | cons y l => exact ⟨(y, l), rfl⟩
          · exact if_neg (List.cons_ne_nil _ _)
        have hJrec : ∀ w σ μ, Jw w σ μ = w 0 * ∑' x, μ x * ENNReal.ofReal (M.c x (σ [])) +
            ∑' y, Jw (fun k => w (k + 1)) (fun l => σ (y :: l))
              (fun x => ∑' x', M.P x' (σ []) (x, y) * μ x') := by
          intro w σ μ
          rw [hJw, hsplit]
          simp only [hJw, hu0, hu1, List.length_cons, List.length_nil]
        have hJscale : ∀ (k : ℝ≥0∞) w σ μ, Jw (fun n => k * w n) σ μ = k * Jw w σ μ := by
          intro k w σ μ
          simp only [hJw, mul_assoc, ENNReal.tsum_mul_left]
        have hulin : ∀ l σ (a b : ℝ≥0∞) μ₁ μ₂, u l σ (fun x => a * μ₁ x + b * μ₂ x) =
            fun x => a * u l σ μ₁ x + b * u l σ μ₂ x := by
          intro l
          induction l with
          | nil => intro σ a b μ₁ μ₂; simp only [hu0]
          | cons y l ih =>
            intro σ a b μ₁ μ₂
            rw [hu1, hu1, hu1, ← ih]
            congr 1
            funext x
            simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, mul_left_comm _ a,
              mul_left_comm _ b]
        have hJlin : ∀ w σ (a b : ℝ≥0∞) μ₁ μ₂, Jw w σ (fun x => a * μ₁ x + b * μ₂ x) =
            a * Jw w σ μ₁ + b * Jw w σ μ₂ := by
          intro w σ a b μ₁ μ₂
          simp only [hJw, hulin, add_mul, mul_add, ENNReal.tsum_add, mul_assoc, ENNReal.tsum_mul_left,
            mul_left_comm _ a, mul_left_comm _ b]
        have hJhom : ∀ w σ (k : ℝ≥0∞) μ, Jw w σ (fun x => k * μ x) = k * Jw w σ μ := by
          intro w σ k μ
          have := hJlin w σ k 0 μ μ
          simp only [zero_mul, add_zero] at this
          exact this
        have hVle : ∀ (ψ : Belief X) y a, obsProb M y ψ a ≤ 1 := by
          intro ψ y a
          calc obsProb M y ψ a = ∑' x', ψ.1 x' * ∑' x, M.P x' a (x, y) := by
                rw [obsProb]; simp only [qJoint]; rw [ENNReal.tsum_comm]
                exact tsum_congr fun x' => by
                  rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun x => mul_comm _ _
            _ ≤ ∑' x', ψ.1 x' * 1 := ENNReal.tsum_le_tsum fun x' => mul_le_mul_right (by
                  calc ∑' x, M.P x' a (x, y) ≤ ∑' p, M.P x' a p :=
                        ENNReal.tsum_comp_le_tsum_of_injective
                          (fun _ _ h => (Prod.ext_iff.1 h).1) _
                    _ = 1 := M.P_sum x' a) _
            _ = 1 := by rw [tsum_congr fun x' => mul_one (ψ.1 x')]; exact ψ.2
        have hq : ∀ (ψ : Belief X) a y x, ∑' x', M.P x' a (x, y) * ψ.1 x' =
            obsProb M y ψ a * (filterT M y ψ a).1 x := by
          intro ψ a y x
          by_cases hV : obsProb M y ψ a = 0
          · rw [hV, zero_mul]
            have : qJoint M ψ a (x, y) ≤ obsProb M y ψ a :=
              ENNReal.le_tsum (f := fun x => qJoint M ψ a (x, y)) x
            rw [hV] at this
            exact le_antisymm this bot_le
          · have hT : obsProb M y ψ a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hVle ψ y a)
            have hfT : (filterT M y ψ a).1 x = qJoint M ψ a (x, y) / obsProb M y ψ a :=
              congrArg (fun z : Belief X => z.1 x) (dif_pos ⟨hV, hT⟩ : filterT M y ψ a = _)
            rw [hfT]
            exact (ENNReal.mul_div_cancel' (fun h => absurd h hV) (fun h => absurd h hT)).symm
        have hJb : ∀ w w' : ℕ → ℝ≥0∞, w 0 = 1 → (∀ k, w (k + 1) = ENNReal.ofReal β * w' k) →
            ∀ σ (ψ : Belief X), Jw w σ ψ.1 = costTilde M ψ (σ []) + ENNReal.ofReal β *
              ∑' y, obsProb M y ψ (σ []) * Jw w' (fun l => σ (y :: l)) (filterT M y ψ (σ [])).1 := by
          intro w w' h0 h1 σ ψ
          rw [hJrec, h0, one_mul, costTilde]
          have : (fun k => w (k + 1)) = fun k => ENNReal.ofReal β * w' k := funext h1
          rw [this]
          simp only [hJscale, hq, hJhom, ENNReal.tsum_mul_left]
        have hsep : ∀ π ψ, sepDiscCost M π β ψ = Jw (fun k => ENNReal.ofReal (β ^ k))
            (fun l => π (runSep M π ψ l.reverse).1 (runSep M π ψ l.reverse).2.1) ψ.1 := by
          intro π ψ
          obtain ⟨σ, hσ⟩ : ∃ σ : List Y → A,
            σ = fun l => π (runSep M π ψ l.reverse).1 (runSep M π ψ l.reverse).2.1 := ⟨_, rfl⟩
          rw [← hσ]
          have hrun : ∀ ys x, (runSep M π ψ ys).2.2 * (runSep M π ψ ys).2.1.1 x =
              u ys.reverse σ ψ.1 x := by
            intro ys
            induction ys with
            | nil => intro x; simp only [runSep, one_mul, List.reverse_nil, hu0]
            | cons y ys ih =>
              intro x
              have ha : π (runSep M π ψ ys).1 (runSep M π ψ ys).2.1 = σ ys.reverse := by
                rw [hσ]; simp only [List.reverse_reverse]
              show (runSep M π ψ ys).2.2 * obsProb M y (runSep M π ψ ys).2.1
                  (π (runSep M π ψ ys).1 (runSep M π ψ ys).2.1) *
                  (filterT M y (runSep M π ψ ys).2.1
                    (π (runSep M π ψ ys).1 (runSep M π ψ ys).2.1)).1 x = _
              rw [mul_assoc, ← hq, List.reverse_cons, huF, ← ha, ← ENNReal.tsum_mul_left]
              exact tsum_congr fun x' => by rw [← ih, mul_left_comm]
          have hterm : ∀ ys : List Y, (runSep M π ψ ys).2.2 * costTilde M (runSep M π ψ ys).2.1
              (π (runSep M π ψ ys).1 (runSep M π ψ ys).2.1) =
              ∑' x, u ys.reverse σ ψ.1 x * ENNReal.ofReal (M.c x (σ ys.reverse)) := by
            intro ys
            rw [costTilde, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun x => ?_
            rw [← hrun, ← mul_assoc, hσ]; simp only [List.reverse_reverse]
          rw [sepDiscCost, hJw]
          simp only [hterm]
          have e1 : ∀ K : List Y → ℝ≥0∞,
              ∑' l, K l = ∑' t : ℕ, ∑' ys : {l : List Y // l.length = t}, K ys.1 := fun K => by
            rw [← ENNReal.tsum_sigma' (fun p : (Σ t : ℕ, {l : List Y // l.length = t}) => K p.2.1)]
            exact ((Equiv.sigmaFiberEquiv (List.length (α := Y))).tsum_eq K).symm
          have e2 : ∀ K : List Y → ℝ≥0∞, ∑' l, K l = ∑' l : List Y, K l.reverse := fun K =>
            ((Equiv.mk (List.reverse (α := Y)) List.reverse List.reverse_reverse
              List.reverse_reverse).tsum_eq K).symm
          rw [e2, e1]
          refine tsum_congr fun t => tsum_congr fun ys => ?_
          rw [List.length_reverse, ys.2]
        have hlscmul : ∀ f g : (List Y → A) → ℝ≥0∞, Continuous f → (∀ σ, f σ ≠ ⊤) →
            LowerSemicontinuous g → LowerSemicontinuous (fun σ => f σ * g σ) := by
          intro f g hf hfin hg σ0 c hc
          replace hc : c < f σ0 * g σ0 := hc
          have hf0 : f σ0 ≠ 0 := by
            intro h; rw [h, zero_mul] at hc; exact ENNReal.not_lt_zero hc
          have h1 : c / f σ0 < g σ0 :=
            (ENNReal.div_lt_iff (Or.inl hf0) (Or.inl (hfin σ0))).2 (by rwa [mul_comm])
          obtain ⟨b, hb1, hb2⟩ := exists_between h1
          have hb : c < f σ0 * b := by
            have := (ENNReal.div_lt_iff (Or.inl hf0) (Or.inl (hfin σ0))).1 hb1
            rwa [mul_comm] at this
          have e1 : ∀ᶠ σ in 𝓝 σ0, c < f σ * b :=
            (((ENNReal.continuous_mul_const (ne_top_of_lt hb2)).comp hf).tendsto σ0).eventually
              (lt_mem_nhds hb)
          filter_upwards [e1, hg σ0 b hb2] with σ h1 h2
          exact h1.trans_le (mul_le_mul_right h2.le _)
        have hlscu : ∀ l μ x, LowerSemicontinuous (fun σ => u l σ μ x) := by
          intro l μ
          induction l using List.reverseRecOn with
          | nil => intro x; simp only [hu0]; exact lowerSemicontinuous_const
          | append_singleton l y ih =>
            intro x
            have : (fun σ => u (l ++ [y]) σ μ x) =
                fun σ => ∑' x', M.P x' (σ l) (x, y) * u l σ μ x' := funext fun σ => huF _ _ _ _ _
            rw [this]
            exact lowerSemicontinuous_tsum fun x' => hlscmul _ _
              ((M.P_cont x' (x, y)).comp (continuous_apply l))
              (fun σ => ne_top_of_le_ne_top ENNReal.one_ne_top (hPle _ _ _)) (ih x')
        have hlscJ : ∀ w : ℕ → ℝ≥0∞, (∀ k, w k ≠ ⊤) → ∀ μ, LowerSemicontinuous (fun σ => Jw w σ μ) := by
          intro w hw μ
          have : (fun σ => Jw w σ μ) = fun σ => ∑' l : List Y, w l.length *
              ∑' x, ENNReal.ofReal (M.c x (σ l)) * u l σ μ x :=
            funext fun σ => by rw [hJw]; simp only [mul_comm (u _ _ _ _)]
          rw [this]
          exact lowerSemicontinuous_tsum fun l => hlscmul _ _ continuous_const (fun _ => hw _)
            (lowerSemicontinuous_tsum fun x => hlscmul _ _
              (ENNReal.continuous_ofReal.comp ((M.c_cont x).comp (continuous_apply l)))
              (fun _ => ENNReal.ofReal_ne_top) (hlscu l μ x))
        have hatt : ∀ μ, ∃ σs : List Y → A, ∀ σ, Jw (fun k => ENNReal.ofReal (β ^ k)) σs μ ≤
            Jw (fun k => ENNReal.ofReal (β ^ k)) σ μ := by
          intro μ
          obtain ⟨σs, -, hσs⟩ := LowerSemicontinuousOn.exists_isMinOn Set.univ_nonempty isCompact_univ
            ((hlscJ (fun k => ENNReal.ofReal (β ^ k)) (fun _ => ENNReal.ofReal_ne_top) μ).lowerSemicontinuousOn
              Set.univ)
          exact ⟨σs, fun σ => hσs (Set.mem_univ σ)⟩
        obtain ⟨W, hW⟩ : ∃ W : Belief X → ℝ≥0∞, ∀ ψ : Belief X,
            W ψ = ⨅ σ, Jw (fun k => ENNReal.ofReal (β ^ k)) σ ψ.1 := ⟨_, fun _ => rfl⟩
        have hw0 : (fun k : ℕ => ENNReal.ofReal (β ^ k)) 0 = 1 := by simp
        have hw1 : ∀ k : ℕ, (fun k : ℕ => ENNReal.ofReal (β ^ k)) (k + 1) =
            ENNReal.ofReal β * (fun k : ℕ => ENNReal.ofReal (β ^ k)) k := fun k => by
          simp only [pow_succ', ENNReal.ofReal_mul hβ0]
        have hWi : ∀ ψ : Belief X, ∃ a, costTilde M ψ a + ENNReal.ofReal β *
            ∑' y, obsProb M y ψ a * W (filterT M y ψ a) ≤ W ψ := by
          intro ψ
          obtain ⟨σs, hσs⟩ := hatt ψ.1
          refine ⟨σs [], ?_⟩
          have hWe : W ψ = Jw (fun k => ENNReal.ofReal (β ^ k)) σs ψ.1 := by
            rw [hW]; exact le_antisymm (iInf_le _ _) (le_iInf hσs)
          rw [hWe, hJb (fun k => ENNReal.ofReal (β ^ k)) (fun k => ENNReal.ofReal (β ^ k)) hw0 hw1 σs ψ]
          refine add_le_add le_rfl (mul_le_mul_right (ENNReal.tsum_le_tsum fun y =>
            mul_le_mul_right ?_ _) _)
          rw [hW]; exact iInf_le _ _
        have hWii : ∀ (ψ : Belief X) a, W ψ ≤ costTilde M ψ a + ENNReal.ofReal β *
            ∑' y, obsProb M y ψ a * W (filterT M y ψ a) := by
          intro ψ a
          choose σy hσy using fun y => hatt (filterT M y ψ a).1
          let σ : List Y → A := fun l => match l with | [] => a | y :: l' => σy y l'
          have h1 := hJb (fun k => ENNReal.ofReal (β ^ k)) (fun k => ENNReal.ofReal (β ^ k)) hw0 hw1 σ ψ
          have h2 : ∀ y, Jw (fun k => ENNReal.ofReal (β ^ k)) (fun l => σ (y :: l))
              (filterT M y ψ a).1 ≤ W (filterT M y ψ a) := fun y => by
            rw [hW]; exact le_iInf (hσy y)
          calc W ψ ≤ Jw (fun k => ENNReal.ofReal (β ^ k)) σ ψ.1 := by rw [hW]; exact iInf_le _ _
            _ = _ := h1
            _ ≤ _ := add_le_add le_rfl (mul_le_mul_right (ENNReal.tsum_le_tsum fun y =>
                mul_le_mul_right (h2 y) _) _)
        have hsel : ∀ f : Belief X → A, (∀ ψ, costTilde M ψ (f ψ) + ENNReal.ofReal β *
            ∑' y, obsProb M y ψ (f ψ) * W (filterT M y ψ (f ψ)) ≤ W ψ) →
            ∀ ψ, sepDiscCost M (fun _ ψ' => f ψ') β ψ ≤ W ψ := by
          intro f hf ψ0
          have hrapp : ∀ ys (ψ : Belief X) y, (runSep M (fun _ ψ' => f ψ') ψ (ys ++ [y])).2.1 =
              (runSep M (fun _ ψ' => f ψ') (filterT M y ψ (f ψ)) ys).2.1 := by
            intro ys ψ y
            induction ys with
            | nil => rfl
            | cons z ys ih =>
              show filterT M z (runSep M (fun _ ψ' => f ψ') ψ (ys ++ [y])).2.1
                  (f (runSep M (fun _ ψ' => f ψ') ψ (ys ++ [y])).2.1) =
                filterT M z (runSep M (fun _ ψ' => f ψ') (filterT M y ψ (f ψ)) ys).2.1
                  (f (runSep M (fun _ ψ' => f ψ') (filterT M y ψ (f ψ)) ys).2.1)
              rw [ih]
          obtain ⟨S, hS⟩ : ∃ S : Belief X → List Y → A, ∀ ψ,
              S ψ = fun l => f (runSep M (fun _ ψ' => f ψ') ψ l.reverse).2.1 := ⟨_, fun _ => rfl⟩
          have hS0 : ∀ ψ, S ψ [] = f ψ := fun ψ => by rw [hS]; rfl
          have hSy : ∀ ψ y, (fun l => S ψ (y :: l)) = S (filterT M y ψ (f ψ)) := fun ψ y => by
            rw [hS, hS]; funext l; simp only [List.reverse_cons, hrapp]
          have htr : ∀ n ψ, Jw (fun k => if k < n then ENNReal.ofReal (β ^ k) else 0) (S ψ) ψ.1 ≤
              W ψ := by
            intro n
            induction n with
            | zero =>
              intro ψ
              have : (fun k : ℕ => if k < 0 then ENNReal.ofReal (β ^ k) else 0) =
                  fun k => 0 * ENNReal.ofReal (β ^ k) := funext fun k => by simp
              rw [this, hJscale, zero_mul]; exact bot_le
            | succ n ih =>
              intro ψ
              rw [hJb _ (fun k => if k < n then ENNReal.ofReal (β ^ k) else 0) (by simp) (fun k => by
                simp only [Nat.add_lt_add_iff_right]
                split_ifs <;> simp [pow_succ', ENNReal.ofReal_mul hβ0]) (S ψ) ψ, hS0]
              refine le_trans (add_le_add le_rfl (mul_le_mul_right (ENNReal.tsum_le_tsum fun y =>
                mul_le_mul_right ?_ _) _)) (hf ψ)
              rw [hSy]; exact ih _
          have hfin : Jw (fun k => ENNReal.ofReal (β ^ k)) (S ψ0) ψ0.1 ≤ W ψ0 := by
            rw [hJw, ENNReal.tsum_eq_iSup_sum]
            refine iSup_le fun s => le_trans ?_ (htr (s.sup List.length + 1) ψ0)
            rw [hJw]
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun l hl => ?_)) (ENNReal.sum_le_tsum s)
            rw [if_pos (Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hl))]
          rw [hS] at hfin
          exact (hsep (fun _ ψ' => f ψ') ψ0).trans_le hfin
        have hJW : ∀ ψ, sepDiscValue M β ψ = W ψ := by
          choose fs hfs using hWi
          intro ψ
          refine le_antisymm ((iInf_le (fun π => sepDiscCost M π β ψ) (fun _ ψ' => fs ψ')).trans
            (hsel fs hfs ψ)) ?_
          rw [hW, sepDiscValue]
          exact le_iInf fun π => by rw [hsep]; exact iInf_le _ _
        have hdc : ∀ ψ a, dcoeTerm M β ψ a = costTilde M ψ a + ENNReal.ofReal β *
            ∑' y, obsProb M y ψ a * W (filterT M y ψ a) := by
          intro ψ a; simp only [dcoeTerm, hJW]
        refine ⟨?_, fun ψ => ?_, fun f hf ψ => ?_⟩
        · intro ψ₁ ψ₂ ψ t _ hψ
          simp only [hJW]
          rw [hW ψ]
          refine le_iInf fun σ => ?_
          have : ψ.1 = fun x => t * ψ₁.1 x + (1 - t) * ψ₂.1 x := funext hψ
          rw [this, hJlin, hW, hW]
          exact add_le_add (mul_le_mul_right (iInf_le _ _) _) (mul_le_mul_right (iInf_le _ _) _)
        · obtain ⟨a, ha⟩ := hWi ψ
          refine ⟨⟨a, ?_⟩, fun a' => ?_⟩
          · rw [hJW, hdc]; exact le_antisymm (hWii ψ a) ha
          · rw [hJW, hdc]; exact hWii ψ a'
        · have hfs : ∀ ψ, costTilde M ψ (f ψ) + ENNReal.ofReal β *
              ∑' y, obsProb M y ψ (f ψ) * W (filterT M y ψ (f ψ)) ≤ W ψ := fun ψ => by
            obtain ⟨a, ha⟩ := hWi ψ
            have := hf ψ a
            rw [hdc, hdc] at this
            exact this.trans ha
          rw [hJW]
          exact le_antisymm (hsel f hfs ψ) (by rw [← hJW]; exact iInf_le _ _)
