-- Prove2me | solution 1 for ConformalRiskControl.monotonized_risk_control
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:14:04.122206+00:00
-- url     : https://prove2.me/submissions/9d612e0e-9f69-4459-aac3-5eb9243ea161

import Mathlib
import Definitions.hex_ee.hex_1b.Def_ConformalRiskControl_Basic

open MeasureTheory ProbabilityTheory Filter

namespace ConformalRiskControl

theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (Λ : Set ℝ) (hΛ : IsCompact Λ)
    (hΛne : Λ.Nonempty) (B α : ℝ) (hαB : α < B) (L : Fin (n + 1) → Ω → ℝ → ℝ)
    (hexch : IsExchangeable P Λ L) (hrc : ∀ i ω, IsRightContOn Λ (L i ω))
    (h5 : ∀ᵐ ω ∂P, ∀ i, LossBounds Λ B α (L i ω)) :
    upperExp P B (fun ω =>
        L (Fin.last n) ω (lhat Λ B α (fun i : Fin n => supRight Λ (L i.castSucc ω))))
      ≤ (α : EReal) := by
  classical
  have env (ω : Ω) (hb : ∀ i, LossBounds Λ B α (L i ω)) (i : Fin (n+1)) :
      AntitoneOn (supRight Λ (L i ω)) Λ ∧ (∀ x ∈ Λ, L i ω x ≤ supRight Λ (L i ω) x) ∧
      LossBounds Λ B α (supRight Λ (L i ω)) := by
    have bd (x : ℝ) : BddAbove (Set.range (fun t : {t : ℝ // t ∈ Λ ∧ x ≤ t} => L i ω t)) :=
      ⟨B, by rintro _ ⟨t,rfl⟩; exact (hb i).1 _ t.2.1⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      letI : Nonempty {t : ℝ // t ∈ Λ ∧ y ≤ t} := ⟨⟨y,hy,le_rfl⟩⟩
      apply ciSup_le
      intro t
      exact le_ciSup (bd x) (⟨t,t.2.1,hxy.trans t.2.2⟩ : {t : ℝ // t ∈ Λ ∧ x ≤ t})
    · intro x hx
      exact le_ciSup (bd x) (⟨x,hx,le_rfl⟩ : {t : ℝ // t ∈ Λ ∧ x ≤ t})
    · intro x hx
      letI : Nonempty {t : ℝ // t ∈ Λ ∧ x ≤ t} := ⟨⟨x,hx,le_rfl⟩⟩
      exact ciSup_le fun t => (hb i).1 _ t.2.1
    · letI : Nonempty {t : ℝ // t ∈ Λ ∧ sSup Λ ≤ t} := ⟨⟨_,hΛ.sSup_mem hΛne,le_rfl⟩⟩
      apply ciSup_le
      intro t
      rw [le_antisymm (le_csSup hΛ.bddAbove t.2.1) t.2.2]
      exact (hb i).2
  have htop : sSup Λ ∈ Λ := hΛ.sSup_mem hΛne
  let top : Λ := ⟨sSup Λ, htop⟩
  let d (q : ℚ) : Λ :=
    if hq : (Λ ∩ Set.Iic (q : ℝ)).Nonempty then
      ⟨sSup (Λ ∩ Set.Iic (q : ℝ)), ((hΛ.inter_right isClosed_Iic).sSup_mem hq).1⟩
    else
      top
  have hd_sandwich {x : ℝ} (hx : x ∈ Λ) {q : ℚ} (hxq : x ≤ (q : ℝ)) :
      x ≤ (d q : ℝ) ∧ (d q : ℝ) ≤ (q : ℝ) := by
    have hne_q : (Λ ∩ Set.Iic (q : ℝ)).Nonempty := ⟨x, hx, hxq⟩
    have hcomp_q : IsCompact (Λ ∩ Set.Iic (q : ℝ)) := hΛ.inter_right isClosed_Iic
    have hd_eq : (d q : ℝ) = sSup (Λ ∩ Set.Iic (q : ℝ)) := by dsimp [d]; rw [dif_pos hne_q]
    rw [hd_eq]
    exact ⟨le_csSup hcomp_q.bddAbove ⟨hx, hxq⟩, (hcomp_q.sSup_mem hne_q).2⟩
  let f (i : Fin (n+1)) (ω : Ω) (x : ℝ) := min (L i ω x) B
  let H (i : Fin (n+1)) (ω : Ω) := supRight Λ (f i ω)
  have bd (i : Fin (n+1)) (ω : Ω) (x : ℝ) :
      BddAbove (Set.range (fun t : {t : ℝ // t ∈ Λ ∧ x ≤ t} => f i ω t)) :=
    ⟨B, by rintro _ ⟨t,rfl⟩; exact min_le_right _ _⟩
  have dom (i : Fin (n+1)) (ω : Ω) {x t : ℝ} (ht : t ∈ Λ) (hxt : x ≤ t) :
      f i ω t ≤ H i ω x := le_ciSup (bd i ω x) ⟨t,ht,hxt⟩
  have anti (i : Fin (n+1)) (ω : Ω) : AntitoneOn (H i ω) Λ := by
    intro x hx y hy hxy
    letI : Nonempty {t : ℝ // t ∈ Λ ∧ y ≤ t} := ⟨⟨y,hy,le_rfl⟩⟩
    exact ciSup_le fun t => dom i ω t.2.1 (hxy.trans t.2.2)
  have rc (i : Fin (n+1)) (ω : Ω) : IsRightContOn Λ (H i ω) := by
    intro x hx
    apply Metric.continuousWithinAt_iff.2
    intro ε hε
    letI : Nonempty {t : ℝ // t ∈ Λ ∧ x ≤ t} := ⟨⟨x,hx,le_rfl⟩⟩
    have low : H i ω x - ε/2 < H i ω x := by linarith
    obtain ⟨t,ht⟩ := (lt_ciSup_iff (bd i ω x)).1 low
    have hr : ContinuousWithinAt (f i ω) (Λ ∩ Set.Ici x) x :=
      (hrc i ω x hx).min continuousWithinAt_const
    obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.1 hr (ε/2) (by linarith)
    rcases eq_or_lt_of_le t.2.2 with he|hs
    · refine ⟨δ,hδ,?_⟩
      intro y hy hdist
      have v := hc hy hdist
      rw [Real.dist_eq,abs_lt] at v
      change H i ω x - ε/2 < f i ω t.val at ht
      rw [← he] at ht
      rw [Real.dist_eq,abs_lt]
      exact ⟨by linarith [dom i ω hy.1 (le_refl y)], by linarith [anti i ω hx hy.1 hy.2]⟩
    · refine ⟨t.val-x,sub_pos.mpr hs,?_⟩
      intro y hy hdist
      rw [Real.dist_eq,abs_lt] at hdist ⊢
      have hyt : y ≤ t.val := by linarith [hdist.2]
      exact ⟨by linarith [dom i ω t.2.1 hyt], by linarith [anti i ω hx hy.1 hy.2]⟩
  let F (z : Λ → ℝ) (x : ℝ) := ⨆ q : {q : ℚ // x ≤ (d q : ℝ)}, min (z (d q)) B
  have repr (i : Fin (n+1)) (ω : Ω) (x : Λ) :
      H i ω x = F (fun t => L i ω t) x := by
    letI : Nonempty {t : ℝ // t ∈ Λ ∧ x.val ≤ t} := ⟨⟨x,x.2,le_rfl⟩⟩
    obtain ⟨q,hq⟩ := exists_rat_gt x.val
    letI : Nonempty {q : ℚ // x.val ≤ (d q : ℝ)} := ⟨⟨q,(hd_sandwich x.2 hq.le).1⟩⟩
    apply le_antisymm
    · apply ciSup_le
      intro t
      apply le_of_forall_pos_le_add
      intro ε hε
      have hr : ContinuousWithinAt (f i ω) (Λ ∩ Set.Ici t.val) t.val :=
        (hrc i ω t.val t.2.1).min continuousWithinAt_const
      obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.1 hr ε hε
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show t.val < t.val+δ by linarith)
      have hd := hd_sandwich t.2.1 hr.le
      have hdist : dist (d r : ℝ) t.val < δ := by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hd.1)]
        linarith [hd.2]
      have hv := hc ⟨(d r).2,hd.1⟩ hdist
      rw [Real.dist_eq,abs_lt] at hv
      have bdr : BddAbove (Set.range (fun q : {q : ℚ // x.val ≤ (d q : ℝ)} => min (L i ω (d q)) B)) :=
        ⟨B, by rintro _ ⟨q,rfl⟩; exact min_le_right _ _⟩
      have key : f i ω (d r) ≤ F (fun t => L i ω t) x :=
        le_ciSup bdr ⟨r,t.2.2.trans hd.1⟩
      linarith [hv.1]
    · exact ciSup_le fun r => dom i ω (d r).2 r.2
  let T (z : Fin (n+1) → Λ → ℝ) (i : Fin (n+1)) (x : Λ) := F (z i) x
  have mT : Measurable T := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro x
    exact Measurable.iSup fun q =>
      ((measurable_pi_apply (d q.val)).comp (measurable_pi_apply i)).min measurable_const
  have exch : IsExchangeable P Λ H := by
    have mZ (σ : Fin (n+1) → Fin (n+1)) : Measurable (fun ω i (x : Λ) => L (σ i) ω x) :=
      measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun x => hexch.1 _ _ x.2
    have eqT (σ : Fin (n+1) → Fin (n+1)) :
        (fun ω i (x : Λ) => H (σ i) ω x) = T ∘ (fun ω i (x : Λ) => L (σ i) ω x) :=
      funext fun ω => funext fun i => funext fun x => repr _ _ _
    constructor
    · intro i x hx
      have hm := mT.comp (mZ id)
      rw [← eqT id] at hm
      exact (measurable_pi_apply (⟨x,hx⟩ : Λ)).comp ((measurable_pi_apply i).comp hm)
    · intro σ
      change P.map (fun ω i (x : Λ) => H (σ i) ω x) = P.map (fun ω i (x : Λ) => H (id i) ω x)
      rw [eqT σ,eqT id,← Measure.map_map mT (mZ σ),← Measure.map_map mT (mZ id),hexch.2 σ]
      rfl
  have eqH (ω : Ω) (hb : ∀ i, LossBounds Λ B α (L i ω)) (i : Fin (n+1)) :
      H i ω = supRight Λ (L i ω) := by
    funext x
    unfold H supRight
    congr 1
    funext t
    exact min_eq_left ((hb i).1 _ t.2.1)
  have bounds : ∀ᵐ ω ∂P, ∀ i, LossBounds Λ B α (H i ω) := by
    filter_upwards [h5] with ω hb i
    rw [eqH ω hb]
    exact (env ω hb i).2.2
  have control (L : Fin (n + 1) → Ω → ℝ → ℝ)
    (hexch : IsExchangeable P Λ L) (hanti : ∀ i ω, AntitoneOn (L i ω) Λ)
    (hrc : ∀ i ω, IsRightContOn Λ (L i ω)) (h5 : ∀ᵐ ω ∂P, ∀ i, LossBounds Λ B α (L i ω)) :
    upperExp P B (fun ω => L (Fin.last n) ω (lhat Λ B α (fun i : Fin n => L i.castSucc ω)))
      ≤ (α : EReal)  := by
    classical
    have attain (f : ℝ → ℝ) (hr : IsRightContOn Λ f) (S : Set ℝ)
        (hS : S = {x ∈ Λ | f x ≤ α}) (hne : S.Nonempty) : sInf S ∈ S := by
      have sub : S ⊆ Λ := fun x hx => (hS ▸ hx : x ∈ {x ∈ Λ | f x ≤ α}).1
      have bd := hΛ.bddBelow.mono sub
      have hcl := csInf_mem_closure hne bd
      have hx := (closure_minimal sub hΛ.isClosed) hcl
      have hc := (hr _ hx).mono (show S ⊆ Λ ∩ Set.Ici (sInf S) from
        fun x h => ⟨sub h, csInf_le bd h⟩)
      nth_rw 1 [hS]
      exact ⟨hx, hc.closure_le hcl continuousWithinAt_const (fun x h => (hS ▸ h : x ∈ {x ∈ Λ | f x ≤ α}).2)⟩
    have hcomp (ω : Ω) (hb : ∀ i, LossBounds Λ B α (L i ω)) (x : ℝ) (hx : x ∈ Λ) :
        empRisk (fun i => L i ω) x ≤ (n:ℝ)/(n+1)*empRisk (fun i : Fin n => L i.castSucc ω) x+B/(n+1) := by
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have H := (hb (Fin.last n)).1 x hx
      unfold empRisk
      rw [Fin.sum_univ_castSucc]
      push_cast
      field_simp [hn']
      nlinarith
    let full (ω : Ω) := {x ∈ Λ | empRisk (fun i => L i ω) x ≤ α}
    have hdet (ω : Ω) (hb : ∀ i, LossBounds Λ B α (L i ω)) :
        sInf (full ω) ∈ full ω ∧
        L (Fin.last n) ω (lhat Λ B α (fun i : Fin n => L i.castSucc ω)) ≤
          L (Fin.last n) ω (sInf (full ω)) := by
      have htop := hΛ.sSup_mem hΛne
      have hne : (full ω).Nonempty := by
        refine ⟨sSup Λ,htop,?_⟩
        apply (div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).2
        calc
          _ ≤ ∑ _ : Fin (n+1), α := Finset.sum_le_sum fun i _ => (hb i).2
          _ = _ := by simp [mul_comm]
      have hrcF : IsRightContOn Λ (empRisk (fun i => L i ω)) := by
        intro x hx
        apply ContinuousWithinAt.div_const
        exact tendsto_finsetSum _ (fun i _ => (hrc i ω x hx).tendsto)
      have hmin := attain _ hrcF (full ω) rfl hne
      refine ⟨hmin, ?_⟩
      let S := {x ∈ Λ | (n:ℝ)/(n+1)*empRisk (fun i : Fin n => L i.castSucc ω) x + B/(n+1) ≤ α}
      have sub : S ⊆ full ω := fun x hx => ⟨hx.1,(hcomp ω hb x hx.1).trans hx.2⟩
      have subΛ : full ω ⊆ Λ := fun _ h => h.1
      change L (Fin.last n) ω (infOrMax Λ S) ≤ _
      unfold infOrMax
      split_ifs with hs
      · have H := csInf_mem_closure hs (hΛ.bddBelow.mono (sub.trans subΛ))
        apply hanti _ _ hmin.1 (closure_minimal (sub.trans subΛ) hΛ.isClosed H)
        exact le_csInf hs fun x hx => csInf_le (hΛ.bddBelow.mono subΛ) (sub hx)
      · exact hanti _ _ hmin.1 htop (le_csSup hΛ.bddAbove hmin.1)
    have htop : sSup Λ ∈ Λ := hΛ.sSup_mem hΛne
    let top : Λ := ⟨sSup Λ, htop⟩
    let d (q : ℚ) : Λ :=
      if hq : (Λ ∩ Set.Iic (q : ℝ)).Nonempty then
        ⟨sSup (Λ ∩ Set.Iic (q : ℝ)), ((hΛ.inter_right isClosed_Iic).sSup_mem hq).1⟩
      else
        top
    have hd_sandwich {x : ℝ} (hx : x ∈ Λ) {q : ℚ} (hxq : x ≤ (q : ℝ)) :
        x ≤ (d q : ℝ) ∧ (d q : ℝ) ≤ (q : ℝ) := by
      have hne_q : (Λ ∩ Set.Iic (q : ℝ)).Nonempty := ⟨x, hx, hxq⟩
      have hcomp_q : IsCompact (Λ ∩ Set.Iic (q : ℝ)) := hΛ.inter_right isClosed_Iic
      have hd_eq : (d q : ℝ) = sSup (Λ ∩ Set.Iic (q : ℝ)) := by dsimp [d]; rw [dif_pos hne_q]
      rw [hd_eq]
      exact ⟨le_csSup hcomp_q.bddAbove ⟨hx, hxq⟩, (hcomp_q.sSup_mem hne_q).2⟩
    let Φ (i : Fin (n + 1)) (z : Fin (n + 1) → Λ → ℝ) : ENNReal :=
      ⨅ q : ℚ,
        if (∑ j : Fin (n + 1), z j (d q)) / ((n + 1 : ℕ) : ℝ) ≤ α then
          ENNReal.ofReal (B - z i (d q))
        else
          ENNReal.ofReal (B - z i top)
    have hmeas_eval (j : Fin (n + 1)) (x : Λ) :
        Measurable fun z : Fin (n + 1) → Λ → ℝ => z j x :=
      (measurable_pi_apply x).comp (measurable_pi_apply j)
    have hmeas_Φ (i : Fin (n + 1)) : Measurable (Φ i) := by
      refine Measurable.iInf fun q => Measurable.ite ?_ ?_ ?_
      · exact measurableSet_le
          ((Finset.univ.measurable_sum fun j _ => hmeas_eval j (d q)).div_const _)
          measurable_const
      · exact (measurable_const.sub (hmeas_eval i (d q))).ennreal_ofReal
      · exact (measurable_const.sub (hmeas_eval i top)).ennreal_ofReal
    let Z_map (ω : Ω) : Fin (n + 1) → Λ → ℝ := fun j (x : Λ) => L j ω x
    have hmeas_Z : Measurable Z_map :=
      measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun x => hexch.1 j x.1 x.2
    have hmeas_Z_perm (σ : Equiv.Perm (Fin (n + 1))) :
        Measurable (fun ω j (x : Λ) => L (σ j) ω x) :=
      measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun x => hexch.1 (σ j) x.1 x.2
    have hΦ_eq (ω : Ω) (hb : ∀ j, LossBounds Λ B α (L j ω)) (i : Fin (n + 1)) :
        Φ i (Z_map ω) = ENNReal.ofReal (B - L i ω (sInf (full ω))) := by
      have hmin := (hdet ω hb).1
      refine le_antisymm ?_ ?_
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        have hε' : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
        let x := sInf (full ω)
        obtain ⟨δ,hδ,H⟩ := Metric.continuousWithinAt_iff.1 (hrc i ω x hmin.1) _ hε'
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x+δ by linarith)
        have hd := hd_sandwich hmin.1 hq.le
        have hdist : dist (d q : ℝ) x < δ := by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hd.1)]; linarith [hd.2]
        have hv := H ⟨(d q).2,hd.1⟩ hdist
        rw [Real.dist_eq, abs_lt] at hv
        have hf : (∑ j, Z_map ω j (d q)) / ((n+1:ℕ):ℝ) ≤ α :=
          (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hanti j ω hmin.1 (d q).2 hd.1) (by positivity)).trans hmin.2
        unfold Φ
        refine (iInf_le _ q).trans ?_
        rw [if_pos hf]
        calc
          _ ≤ ENNReal.ofReal ((B - L i ω x) + (ε:ℝ)) := ENNReal.ofReal_le_ofReal (by change B - L i ω (d q) ≤ _; linarith [hv.1])
          _ ≤ _ := by simpa [x] using ENNReal.ofReal_add_le (p := B-L i ω x) (q := (ε:ℝ))
      · apply le_iInf
        intro q
        split_ifs with hf
        · apply ENNReal.ofReal_le_ofReal
          exact sub_le_sub_left (hanti i ω hmin.1 (d q).2 (csInf_le (hΛ.bddBelow.mono (fun _ h => h.1 : full ω ⊆ Λ)) ⟨(d q).2,hf⟩)) B
        · exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hanti i ω hmin.1 htop (le_csSup hΛ.bddAbove hmin.1)) B)
    let D (i : Fin (n+1)) := ∫⁻ ω, Φ i (Z_map ω) ∂P
    have heq (i : Fin (n+1)) : D i = D (Fin.last n) := by
      let σ := Equiv.swap (Fin.last n) i
      have hs (ω : Ω) : Φ (Fin.last n) (fun j x => L (σ j) ω x) = Φ i (Z_map ω) := by
        unfold Φ
        congr 1
        funext q
        simp only [Z_map, σ, Equiv.swap_apply_left]
        rw [Equiv.sum_comp (Equiv.swap (Fin.last n) i) (fun j => L j ω (d q))]
      unfold D
      simp_rw [← hs]
      rw [← lintegral_map (hmeas_Φ _) (hmeas_Z_perm σ), hexch.2 σ, lintegral_map (hmeas_Φ _) hmeas_Z]
    let k : ENNReal := (n+1:ℕ)
    let c := ENNReal.ofReal (B-α)
    have hsum : ∀ᵐ ω ∂P, k*c ≤ ∑ i, Φ i (Z_map ω) := by
      filter_upwards [h5] with ω hb
      simp_rw [hΦ_eq ω hb]
      let x := sInf (full ω)
      have hm := (hdet ω hb).1
      have H := (div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).1 hm.2
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.2 ((hb i).1 _ hm.1))]
      have R : ((n+1:ℕ):ℝ)*(B-α) ≤ ∑ i, (B - L i ω (sInf (full ω))) := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      simpa only [k,c, ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity : 0 ≤ ((n+1:ℕ):ℝ))] using ENNReal.ofReal_le_ofReal R
    have H := lintegral_mono_ae hsum
    rw [lintegral_const, measure_univ, mul_one, lintegral_finsetSum Finset.univ (f := fun i ω => Φ i (Z_map ω)) (fun i _ => (hmeas_Φ i).comp hmeas_Z)] at H
    change k*c ≤ ∑ i, D i at H
    have H' : c ≤ D (Fin.last n) := by
      apply (ENNReal.mul_le_mul_iff_right (a := k) (by simp [k]) (by simp [k])).1
      calc
        _ ≤ _ := H
        _ = _ := by simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, k]
    let X (ω : Ω) := L (Fin.last n) ω (lhat Λ B α (fun i : Fin n => L i.castSucc ω))
    have HH : c ≤ ∫⁻ ω, ENNReal.ofReal (B-X ω) ∂P := by
      refine H'.trans (lintegral_mono_ae ?_)
      filter_upwards [h5] with ω hb
      rw [hΦ_eq ω hb]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hdet ω hb).2 B)
    have HH' := EReal.coe_ennreal_le_coe_ennreal_iff.2 HH
    dsimp only [c] at HH'
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast sub_nonneg.mpr hαB.le)] at HH'
    unfold upperExp
    calc
      _ ≤ (B:EReal) - ((B-α:ℝ):EReal) := EReal.sub_le_sub le_rfl HH'
      _ = _ := by norm_cast; ring
  refine le_trans ?_ (control H exch anti rc bounds)
  unfold upperExp
  apply EReal.sub_le_sub le_rfl
  apply EReal.coe_ennreal_le_coe_ennreal_iff.2
  apply lintegral_mono_ae
  filter_upwards [h5] with ω hb
  simp_rw [eqH ω hb]
  apply ENNReal.ofReal_le_ofReal
  apply sub_le_sub_left
  apply (env ω hb _).2.1
  unfold lhat infOrMax
  split_ifs with hs
  · exact (closure_minimal (fun _ h => h.1) hΛ.isClosed) (csInf_mem_closure hs (hΛ.bddBelow.mono (fun _ h => h.1)))
  · exact htop

end ConformalRiskControl
