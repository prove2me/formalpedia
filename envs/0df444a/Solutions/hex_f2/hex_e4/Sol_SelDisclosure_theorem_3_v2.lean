-- Prove2me | solution 1 for SelDisclosure.theorem_3_v2
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:07.194122+00:00
-- url     : https://prove2.me/submissions/f9f0b9c4-0b8d-4f26-8144-383c0c85f4d3

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_3c.hex_57.Def_SelDisclosure_burden
open MeasureTheory ProbabilityTheory

open SelDisclosure

noncomputable section

universe u
open scoped ENNReal
open Filter Topology

private abbrev X := ULift.{u} Bool
private abbrev T := ℝ × Fin 2
private abbrev M := X.{u} → ℝ

private def f (x : ℝ) := (12/5)*x*(1-x)*(1+3*x)
private def g := (Set.Icc (0:ℝ) 1).indicator f
private def F (x : ℝ) := (12/5)*(x^2/2+2*x^3/3-3*x^4/4)

private theorem antideriv (a b : ℝ) : ∫ x in a..b, f x = F b - F a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _; unfold F f
    convert! (by
      exact (HasDerivAt.const_mul (12/5:ℝ) (((((hasDerivAt_id' x).pow 2).div_const 2).add
        ((((hasDerivAt_id' x).pow 3).const_mul 2).div_const 3)).sub
          ((((hasDerivAt_id' x).pow 4).const_mul 3).div_const 4))) :
      HasDerivAt (fun y => (12/5:ℝ)*(y^2/2+2*y^3/3-3*y^4/4)) _ x) using 1 <;> ring
  · exact (show Continuous f by unfold f; fun_prop).intervalIntegrable _ _

private theorem gi : Integrable g :=
  (show Continuous f by unfold f; fun_prop).integrableOn_Icc.integrable_indicator measurableSet_Icc

private theorem gc : Continuous g := by
  apply continuous_indicator _ (show Continuous f by unfold f; fun_prop).continuousOn
  intro x hx
  rw [frontier_Icc (by norm_num : (0:ℝ) ≤ 1)] at hx
  simp at hx
  rcases hx with rfl|rfl <;> norm_num [f]

private theorem pos (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) : 0 < g x := by
  rw [g,Set.indicator_of_mem (Set.Ioo_subset_Icc_self hx)]
  have h := hx.1
  have h' := sub_pos.mpr hx.2
  unfold f; positivity

private theorem gn (x : ℝ) : 0 ≤ g x := by
  by_cases h : x ∈ Set.Icc (0:ℝ) 1
  · rw [g,Set.indicator_of_mem h]
    have h0 := h.1
    have h1 := sub_nonneg.mpr h.2
    unfold f; positivity
  · simp [g,h]

private def G : Game 2 X.{u} where
  θ := fun i => i.val
  θ_mono := by intro i j h; exact Nat.cast_le.mpr h
  prior := fun _ => 1/2
  prior_nonneg := by intro _; norm_num
  prior_sum := by norm_num [Fin.sum_univ_two]
  f := fun i d => if i = 0 then 1/2 else if d.down then 1 else 0
  f_nonneg := by intro i d; split_ifs <;> norm_num
  f_sum := by
    intro i
    refine (Fintype.sum_equiv Equiv.ulift _ (fun d : Bool => if i = 0 then
      (1:ℝ)/2 else if d then 1 else 0) (fun _ => rfl)).trans ?_
    fin_cases i <;> norm_num [Fintype.sum_bool]
  g := fun _ => g
  g_nonneg := fun _ => gn
  g_support := fun _ _ hx => Set.indicator_of_notMem hx _
  g_integrable := fun _ => gi
  g_total := by
    intro _
    rw [g, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), antideriv]
    norm_num [F]

private theorem reg : Regular G.{u} := by
  refine ⟨by intro _; norm_num [G],?_,fun _ => pos⟩
  intro i j h
  have he := congrFun h ⟨false⟩
  fin_cases i <;> fin_cases j <;> simp +decide [G] at he ⊢

private def ν := volume.withDensity (fun x => ENNReal.ofReal (g x))
private instance : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal gi.hasFiniteIntegral
private instance : IsFiniteMeasure (typeLaw G.{u}) := by
  constructor
  rw [typeLaw,Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (measure_lt_top (ν.map (fun x => (x,j))) _)

private theorem supp : ∀ᵐ x ∂ν, x ∈ Set.Ioc (0:ℝ) 1 := by
  rw [ν, ae_withDensity_iff gc.measurable.ennreal_ofReal]
  have hz : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with x hx hn
  have h : x ∈ Set.Icc (0:ℝ) 1 := by by_contra hh; simp [g,hh] at hn
  exact ⟨lt_of_le_of_ne h.1 hx.symm,h.2⟩

private theorem mass {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (ν (Set.Ioc a b)).toReal = F b - F a ∧ 0 < ν (Set.Ioc a b) := by
  have he : (ν (Set.Ioc a b)).toReal = ∫ x in Set.Ioc a b, g x := by
    rw [ν,withDensity_apply _ measurableSet_Ioc,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall gn) gc.aestronglyMeasurable]
  have hp : 0 < ∫ x in Set.Ioc a b, g x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall gn) gi.integrableOn).mpr
    apply lt_of_lt_of_le (show 0 < volume (Set.Ioo a b) by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
    apply measure_mono
    intro x hx
    exact ⟨(pos x ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩).ne',⟨hx.1,hx.2.le⟩⟩
  refine ⟨?_, ENNReal.toReal_pos_iff.mp (he.symm ▸ hp) |>.1⟩
  rw [he, ← antideriv,intervalIntegral.integral_of_le hab.le]
  exact setIntegral_congr_fun measurableSet_Ioc (fun x hx =>
    Set.indicator_of_mem (show x ∈ Set.Icc (0:ℝ) 1 from ⟨ha.trans hx.1.le,hx.2.trans hb⟩) f)

private theorem im (x : ℝ) (hx : 0 ≤ x) : imitMass G.{u} 0 1 x = x/2 := by
  have he : distFactor G.{u}.f 0 1 = 2 := by
    apply le_antisymm
    · apply iSup_le
      rintro ⟨_|_⟩ <;> norm_num [G,ENNReal.ofReal_div_of_pos]
    · apply le_iSup_of_le (ULift.up true)
      norm_num [G,ENNReal.ofReal_div_of_pos]
  rw [imitMass, he, ENNReal.toReal_div, ENNReal.toReal_ofReal hx]; norm_num

variable {σ : Kernel T M.{u}} {β : M.{u} → Fin 2 → ℝ}
private def pinned (σ : Kernel T M.{u}) (β : M.{u} → Fin 2 → ℝ) :=
  ∀ j : Fin 2, ∀ μ ∈ Set.Ioc (0 : ℝ) 1, G.{u}.θ j < uhat G β j μ →
    σ (μ, j) {m | ∃ k ∈ targets G β j μ, ∃ μ' : ℝ,
      burden G β k (uhat G β k (imitMass G.{u} j k μ)) = (μ' : WithTop ℝ) ∧
      m = dataset G (μ', k)}ᶜ = 0

private def act (β : M.{u} → Fin 2 → ℝ) := fun m => β m 1
private theorem pm (m : M.{u}) : postMean G.{u} β m = act β m := by
  simp [act,postMean,G,Fin.sum_univ_two]

private theorem opt (h : IsImitationEq_v2 G σ β) (j : Fin 2) {x : ℝ}
    (hx : x ∈ Set.Ioc (0:ℝ) 1) : ∀ᵐ m ∂σ (x,j),
    CanSend (dataset G (x,j)) m ∧ act β m = uhat G β j x ∧
    ∀ n, CanSend (dataset G (x,j)) n → act β n ≤ act β m := by
  have hh : ∀ᵐ m ∂σ (x,j), CanSend (dataset G (x,j)) m ∧
      ∀ n, CanSend (dataset G (x,j)) n → postMean G β n ≤ postMean G β m :=
    h.1.2.2.2 _ (Set.Ioc_subset_Icc_self hx)
  filter_upwards [hh] with m hm
  refine ⟨hm.1,?_,by simpa only [pm] using hm.2⟩
  rw [← pm]
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨m,hm.1,rfl⟩,?_⟩
  rintro _ ⟨n,hn,rfl⟩; exact hm.2 _ hn

private theorem high (h : IsImitationEq_v2 G σ β) {x : ℝ}
    (hx : x ∈ Set.Ioc (0:ℝ) 1) : σ (x,1) = Measure.dirac (dataset G (x,1)) := by
  have := h.1.1
  obtain ⟨m,_,he,_⟩ := (opt h 1 hx).exists
  apply (h.2.2 (x,1) hx).2
  change ¬ G.{u}.θ 1 < uhat G β 1 x
  rw [← he,show G.{u}.θ 1 = 1 by simp [G],act]
  have hs := (h.1.2.1 m).2
  rw [Fin.sum_univ_two] at hs
  linarith [(h.1.2.1 m).1 0]

private def event (σ : Kernel T M.{u}) (j : Fin 2) (A : Set M.{u}) :=
  jointLaw G σ {p | p.1.2 = j ∧ p.2 ∈ A}

private theorem eventFormula (h : IsImitationEq_v2 G σ β) (j : Fin 2) {A : Set M.{u}}
    (ha : MeasurableSet A) : event σ j A = ENNReal.ofReal (1/2) * ∫⁻ x, σ (x,j) A ∂ν := by
  have := h.1.1
  let B : Set (T × M.{u}) := {p | p.1.2 = j ∧ p.2 ∈ A}
  have hb : MeasurableSet B := (measurable_fst (measurable_snd (measurableSet_singleton _))).inter
    (measurable_snd ha)
  change jointLaw G σ B = _
  rw [jointLaw,Measure.compProd_apply hb]
  have he : (fun t => σ t (Prod.mk t ⁻¹' B)) =
      fun t => if t.2 = j then σ t A else 0 := by
    ext t
    by_cases ht : t.2 = j
    · simp [B,Set.preimage,ht]
    · simp [B,Set.preimage,ht]
  rw [he,typeLaw,lintegral_finsetSum_measure,Finset.sum_eq_single j]
  · rw [lintegral_smul_measure,smul_eq_mul,lintegral_map
      (show Measurable (fun t => if t.2 = j then σ t A else 0) from
        Measurable.ite (measurable_snd (measurableSet_singleton _))
          (Kernel.measurable_coe _ ha) measurable_const) (by fun_prop)]
    simp only [if_true]
    rfl
  · intro i _ hij
    rw [lintegral_smul_measure,lintegral_map
      (show Measurable (fun t => if t.2 = j then σ t A else 0) from
        Measurable.ite (measurable_snd (measurableSet_singleton _))
          (Kernel.measurable_coe _ ha) measurable_const) (by fun_prop)]
    simp [hij]
  · simp

private theorem eventPos (h : IsImitationEq_v2 G σ β) (j : Fin 2) {A : Set M.{u}}
    (ha : MeasurableSet A) {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (he : ∀ x ∈ Set.Ioc a b, ∀ᵐ m ∂σ (x,j), m ∈ A) : 0 < event σ j A := by
  have := h.1.1
  rw [eventFormula h j ha]
  refine ENNReal.mul_pos (by norm_num) (ne_of_gt (lt_of_lt_of_le (mass h0 hab hb).2 ?_))
  rw [← lintegral_indicator_one measurableSet_Ioc]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem hx]
    change 1 ≤ σ (x,j) A
    rw [measure_congr (show A =ᵐ[σ (x,j)] Set.univ from
      (he x hx).mono (fun _ hm => propext (iff_true_intro hm))),measure_univ]
  · rw [Set.indicator_of_notMem hx]; exact bot_le

private theorem noAtom (h : IsImitationEq_v2 G σ β) (m : M.{u}) (hm : 0 < act β m) :
    event σ 0 {m} = 0 := by
  have := h.1.1
  have h1 : event σ 1 {m} = 0 := by
    rw [eventFormula h 1 (measurableSet_singleton _)]
    have hz : ∀ᵐ x ∂ν, x ≠ m ⟨true⟩ := by unfold ν; simp [ae_iff]
    have he : (fun x => σ (x,1) {m}) =ᵐ[ν] 0 := by
      filter_upwards [supp,hz] with x hx hn
      rw [high h hx, Measure.dirac_apply,Set.indicator_of_notMem]
      · rfl
      · intro he; apply hn
        rw [← (show dataset G (x,1) = m from he)]; simp [G,dataset]
    rw [lintegral_congr_ae he]; simp
  have hs : MeasurableSet ({m} : Set M.{u}) := measurableSet_singleton _
  unfold event at *
  rw [h.1.2.2.1.2 1 _ hs, lintegral_singleton] at h1
  rw [h.1.2.2.1.2 0 _ hs, lintegral_singleton]
  have hp : ENNReal.ofReal (β m 1) ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  rw [(mul_eq_zero.mp h1).resolve_left hp,mul_zero]

private theorem highPos (h : IsImitationEq_v2 G σ β)
    (mono : MonotoneOn (uhat G β 1) (Set.Ioc 0 1)) {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    0 < uhat G β 1 x := by
  by_contra! hn
  let A := {m | act β m ≤ 0}
  have ha : MeasurableSet A := measurableSet_le (h.1.2.2.1.1 1) measurable_const
  have hp : 0 < event σ 1 A := by
    apply eventPos h 1 ha le_rfl hx.1 hx.2
    intro y hy
    have hy' : y ∈ Set.Ioc (0:ℝ) 1 := ⟨hy.1,hy.2.trans hx.2⟩
    filter_upwards [opt h 1 hy'] with m hm
    exact hm.2.1.trans_le ((mono hy' hx hy.2).trans hn)
  unfold event at hp
  rw [h.1.2.2.1.2 1 A ha] at hp
  apply hp.ne'
  exact setLIntegral_eq_zero ha (fun m hm => ENNReal.ofReal_eq_zero.mpr hm)

private theorem half {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) : x/2 ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨by linarith [hx.1],by linarith [hx.2]⟩

private theorem low (h : IsImitationEq_v2 G σ β) (p : pinned σ β)
    (mono : MonotoneOn (uhat G β 1) (Set.Ioc 0 1)) {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    uhat G β 0 x = uhat G β 1 (x/2) ∧
      ∀ᵐ m ∂σ (x,0), ∃ a : ℝ, burden G β 1 (uhat G β 1 (x/2)) = (a : WithTop ℝ) ∧
        m = dataset G (a,1) := by
  have := h.1.1
  obtain ⟨m,_,hm,hmax⟩ := (opt h 0 hx).exists
  obtain ⟨n,hn,he,hnmax⟩ := (opt h 1 (half hx)).exists
  have hlo : uhat G β 1 (x/2) ≤ uhat G β 0 x := by
    rw [← hm,← he]
    apply hmax _ ⟨hn.1,hn.2.trans ?_⟩
    rintro ⟨_|_⟩ <;> simp [G,dataset,div_eq_mul_inv] <;> linarith [hx.1]
  have hpos := (highPos h mono (half hx)).trans_le hlo
  have hs := p 0 x hx (by simpa [G] using hpos)
  have hp : ∀ᵐ m ∂σ (x,0), ∃ a : ℝ, burden G β 1 (uhat G β 1 (x/2)) = (a : WithTop ℝ) ∧
        m = dataset G (a,1) := by
    rw [ae_iff]
    apply measure_mono_null _ hs
    intro y hy
    rintro ⟨k,hk,a,ha,rfl⟩
    have hk' : (0 : Fin 2) < k := hk.1
    have : k = 1 := by omega
    subst k; rw [im x hx.1.le] at ha
    exact hy ⟨a,ha,rfl⟩
  refine ⟨le_antisymm ?_ hlo,hp⟩
  obtain ⟨y,⟨hy,he',_⟩,a,_,rfl⟩ := ((opt h 0 hx).and hp).exists
  rw [← he',← he]
  apply hnmax _ ⟨hy.1,?_⟩
  have ht := hy.2 ⟨true⟩
  rintro ⟨_|_⟩ <;> simp [G,dataset,div_eq_mul_inv] at ht ⊢ <;> linarith

private theorem growing (h : IsImitationEq_v2 G σ β) (p : pinned σ β)
    (mono : MonotoneOn (uhat G β 1) (Set.Ioc 0 1))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1/2) :
    uhat G β 1 a < uhat G β 1 b := by
  have := h.1.1
  have ha' : a ∈ Set.Ioc (0 : ℝ) 1 := ⟨ha,by linarith⟩
  have hb' : b ∈ Set.Ioc (0 : ℝ) 1 := ⟨ha.trans hab,by linarith⟩
  apply lt_of_le_of_ne (mono ha' hb' hab.le)
  intro he
  obtain ⟨m,⟨_,hm,_⟩,y,hy,hym⟩ := ((opt h 0 (show 2*b ∈ Set.Ioc (0 : ℝ) 1 from
    ⟨by linarith,by linarith⟩)).and (low h p mono (by exact ⟨by linarith,by linarith⟩)).2).exists
  have hh := (low h p mono (show 2*b ∈ Set.Ioc (0 : ℝ) 1 from ⟨by linarith,by linarith⟩)).1
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh hy
  have hpos := (highPos h mono hb')
  have hz := noAtom h m (by rw [hm,hh]; exact hpos)
  apply hz.not_gt
  apply eventPos h 0 (measurableSet_singleton m) (show 0 ≤ 2*a by linarith)
    (show 2*a < 2*b by linarith) (by linarith)
  intro x hx
  have hx' : x ∈ Set.Ioc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hl := mono ha' (half hx') (by linarith [hx.1])
  have hu := mono (half hx') hb' (by linarith [hx.2])
  have he' : uhat G β 1 (x/2) = uhat G β 1 b := le_antisymm hu (he ▸ hl)
  filter_upwards [(low h p mono hx').2] with z hz
  obtain ⟨y',hy',rfl⟩ := hz
  rw [he',hy] at hy'
  have hyy : y = y' := WithTop.coe_injective hy'
  rw [← hyy, hym]; exact Set.mem_singleton _

private theorem actual (h : IsImitationEq_v2 G σ β) (p : pinned σ β)
    (mono : MonotoneOn (uhat G β 1) (Set.Ioc 0 1))
    {a : ℝ} (ha : 0 < a) (ha' : a < 1/2) {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (j : Fin 2) : ∀ᵐ m ∂σ (x,j), (act β m ≤ uhat G β 1 a ↔ x ≤ if j = 0 then 2*a else a) := by
  have ht : a ∈ Set.Ioc (0:ℝ) 1 := ⟨ha,by linarith⟩
  have step (y : ℝ) (hy : y ∈ Set.Ioc (0:ℝ) 1) :
      uhat G β 1 y ≤ uhat G β 1 a ↔ y ≤ a := by
    refine ⟨fun hle => ?_,mono hy ht⟩
    by_contra! hn
    have hm : min y (1/2) ∈ Set.Ioc (0:ℝ) 1 := ⟨lt_min hy.1 (by norm_num),(min_le_left _ _).trans hy.2⟩
    exact (growing h p mono ha (lt_min hn ha') (min_le_right _ _)).not_ge
      ((mono hm hy (min_le_left _ _)).trans hle)
  filter_upwards [opt h j hx] with m hm
  rw [hm.2.1]
  fin_cases j
  · change uhat G β 0 x ≤ _ ↔ x ≤ 2*a
    rw [(low h p mono hx).1,step _ (half hx)]; constructor <;> intro <;> linarith
  · exact step _ hx

private theorem onInterval (h : IsImitationEq_v2 G σ β) (j : Fin 2) {A : Set M.{u}}
    (ha : MeasurableSet A) {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (he : ∀ x ∈ Set.Ioc (0:ℝ) 1, ∀ᵐ m ∂σ (x,j), m ∈ A ↔ x ∈ Set.Ioc a b) :
    (event σ j A).toReal = (1/2)*(F b - F a) := by
  have := h.1.1
  rw [eventFormula h j ha]
  have hh : (fun x => σ (x,j) A) =ᵐ[ν] (Set.Ioc a b).indicator 1 := by
    filter_upwards [supp] with x hx
    by_cases hy : x ∈ Set.Ioc a b
    · have he' : A =ᵐ[σ (x,j)] Set.univ := (he x hx).mono fun m hn =>
        propext (iff_true_intro (hn.mpr hy))
      rw [Set.indicator_of_mem hy,measure_congr he',measure_univ]; rfl
    · have he' : A =ᵐ[σ (x,j)] (∅ : Set M.{u}) :=
        (he x hx).mono fun m hn => propext (iff_false_intro (mt hn.mp hy))
      rw [Set.indicator_of_notMem hy,measure_congr he',measure_empty]
  rw [lintegral_congr_ae hh,lintegral_indicator_one measurableSet_Ioc,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),(mass h0 hab hb).1]

private theorem compareMass (h : IsImitationEq_v2 G σ β) (i j : Fin 2) {A : Set M.{u}}
    (ha : MeasurableSet A) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : ∀ m ∈ A, c * β m i ≤ d * β m j) :
    c * (event σ i A).toReal ≤ d * (event σ j A).toReal := by
  have := h.1.1
  haveI : IsFiniteMeasure (jointLaw G σ) := by unfold jointLaw; infer_instance
  have hh : ENNReal.ofReal c * event σ i A ≤ ENNReal.ofReal d * event σ j A := by
    unfold event
    rw [h.1.2.2.1.2 _ _ ha,h.1.2.2.1.2 _ _ ha,
      ← lintegral_const_mul _ (h.1.2.2.1.1 i).ennreal_ofReal,
      ← lintegral_const_mul _ (h.1.2.2.1.1 j).ennreal_ofReal]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem ha] with m hm
    rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul hd]
    exact ENNReal.ofReal_le_ofReal (he m hm)
  have hf : event σ j A ≠ ⊤ := measure_ne_top _ _
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hh
  rwa [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal hd] at ht

private theorem impossible (h : IsImitationEq_v2 G σ β) (p : pinned σ β)
    (mono : MonotoneOn (uhat G β 1) (Set.Ioc 0 1)) : False := by
  let a : ℝ := 1/16
  let b : ℝ := 1/8
  let v := uhat G β 1 a
  let A := {m | act β m ≤ v}
  let B := {m | v < act β m ∧ act β m ≤ uhat G β 1 b}
  have hm : Measurable (act β) := h.1.2.2.1.1 1
  have ha : MeasurableSet A := measurableSet_le hm measurable_const
  have hb : MeasurableSet B := (measurableSet_lt measurable_const hm).inter
    (measurableSet_le hm measurable_const)
  have a' (j : Fin 2) : (event σ j A).toReal = (1/2)*(F (if j = 0 then 2*a else a) - F 0) := by
    apply onInterval h j ha le_rfl (by unfold a; split <;> norm_num) (by unfold a; split <;> norm_num)
    intro x hx
    filter_upwards [actual h p mono (a := a) (by unfold a; norm_num) (by unfold a; norm_num) hx j] with m hm'
    exact hm'.trans (and_iff_right hx.1).symm
  have b' (j : Fin 2) : (event σ j B).toReal =
      (1/2)*(F (if j = 0 then 2*b else b) - F (if j = 0 then 2*a else a)) := by
    apply onInterval h j hb (by unfold a; split <;> norm_num) (by unfold a b; split <;> norm_num)
      (by unfold b; split <;> norm_num)
    intro x hx
    filter_upwards [actual h p mono (a := a) (by unfold a; norm_num) (by unfold a; norm_num) hx j,
      actual h p mono (a := b) (by unfold b; norm_num) (by unfold b; norm_num) hx j] with m hm' hn
    exact and_congr (not_le.symm.trans ((not_congr hm').trans not_le)) hn
  have hv : 0 ≤ v := (highPos h mono (x := a) (by unfold a;norm_num)).le
  have hv' : 0 ≤ 1-v := by
    have := h.1.1
    obtain ⟨m,_,he,_⟩ := (opt h 1 (x := a) (by unfold a; norm_num)).exists
    have hs := (h.1.2.1 m).2
    rw [Fin.sum_univ_two] at hs
    change act β m = v at he
    unfold act at he; linarith [(h.1.2.1 m).1 0]
  have hi := compareMass h 1 0 ha (1-v) v hv' hv (by
    intro m hx
    change β m 1 ≤ v at hx
    have hs := (h.1.2.1 m).2
    rw [Fin.sum_univ_two] at hs
    nlinarith)
  have hj := compareMass h 0 1 hb v (1-v) hv hv' (by
    intro m hx
    have hx' : v < β m 1 := hx.1
    have hs := (h.1.2.1 m).2
    rw [Fin.sum_univ_two] at hs
    nlinarith)
  rw [a',a'] at hi
  rw [b',b'] at hj
  norm_num [F,a,b] at hi hj
  linarith

private theorem gd : ∀ n : ℕ, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (leftDerivIter g n) (Set.Iic x) x := by
  suffices h : ∀ n, ∃ f : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ Set.EqOn (leftDerivIter g n) f (Set.Ioc 0 1) by
    intro n x hx
    obtain ⟨f,hf,he⟩ := h n
    apply ((hf.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
      _ (he hx)).differentiableWithinAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1), self_mem_nhdsWithin] with y hy hy'
    exact he ⟨hy, le_trans hy' hx.2⟩
  intro n
  induction n with
  | zero =>
    refine ⟨f, by unfold f; fun_prop, ?_⟩
    intro x hx
    simp [leftDerivIter, g, Set.indicator_of_mem (Set.Ioc_subset_Icc_self hx)]
  | succ n ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨deriv f, (contDiff_succ_iff_deriv.mp (hf.of_le (show ⊤ + 1 ≤ _ from le_top))).2.2, ?_⟩
    intro x hx
    rw [leftDerivIter]
    apply HasDerivWithinAt.derivWithin _ (uniqueDiffWithinAt_Iic x)
    apply (hf.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq _ (he hx)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1), self_mem_nhdsWithin] with y hy hy'
    exact he ⟨hy, le_trans hy' hx.2⟩

private theorem uniformCounterexample : ¬ (∀ {J : ℕ} {D : Type u} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (hreg : Regular G),
    (∃ (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ),
      IsImitationEq_v2 G σ β ∧
      (∀ j : Fin J, ContinuousOn (uhat G β j) (Set.Ioc 0 1) ∧
        MonotoneOn (uhat G β j) (Set.Ioc 0 1)) ∧
      ∀ j : Fin J, ∀ μ ∈ Set.Ioc (0 : ℝ) 1, G.θ j < uhat G β j μ →
        σ (μ, j) {m | ∃ k ∈ targets G β j μ, ∃ μ' : ℝ,
          burden G β k (uhat G β k (imitMass G j k μ)) = (μ' : WithTop ℝ) ∧
          m = dataset G (μ', k)}ᶜ = 0) ∧
    ∀ (σ₁ : Kernel (ℝ × Fin J) (D → ℝ)) (β₁ : (D → ℝ) → Fin J → ℝ)
      (σ₂ : Kernel (ℝ × Fin J) (D → ℝ)) (β₂ : (D → ℝ) → Fin J → ℝ),
      IsImitationEq_v2 G σ₁ β₁ → IsImitationEq_v2 G σ₂ β₂ →
        (∀ j : Fin J, ∀ μ ∈ Set.Ioc (0 : ℝ) 1, uhat G β₁ j μ = uhat G β₂ j μ) ∧
        ∀ᵐ m ∂(msgLaw G σ₁ ⊓ msgLaw G σ₂), postMean G β₁ m = postMean G β₂ m) := by
  intro h
  have ht : MainTextData G.{u} := ⟨g, fun _ => rfl, gc.continuousOn, by simp [g,f], gd⟩
  obtain ⟨σ,β,he,hm,hp⟩ := (h G.{u} ht reg).1
  exact impossible he hp (hm 1).2

-- Fix the universe for the platform’s closed contradiction check.
theorem solution : ¬ (∀ {J : ℕ} {D : Type} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (hreg : Regular G),
    (∃ (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ),
      IsImitationEq_v2 G σ β ∧
      (∀ j : Fin J, ContinuousOn (uhat G β j) (Set.Ioc 0 1) ∧
        MonotoneOn (uhat G β j) (Set.Ioc 0 1)) ∧
      ∀ j : Fin J, ∀ μ ∈ Set.Ioc (0 : ℝ) 1, G.θ j < uhat G β j μ →
        σ (μ, j) {m | ∃ k ∈ targets G β j μ, ∃ μ' : ℝ,
          burden G β k (uhat G β k (imitMass G j k μ)) = (μ' : WithTop ℝ) ∧
          m = dataset G (μ', k)}ᶜ = 0) ∧
    ∀ (σ₁ : Kernel (ℝ × Fin J) (D → ℝ)) (β₁ : (D → ℝ) → Fin J → ℝ)
      (σ₂ : Kernel (ℝ × Fin J) (D → ℝ)) (β₂ : (D → ℝ) → Fin J → ℝ),
      IsImitationEq_v2 G σ₁ β₁ → IsImitationEq_v2 G σ₂ β₂ →
        (∀ j : Fin J, ∀ μ ∈ Set.Ioc (0 : ℝ) 1, uhat G β₁ j μ = uhat G β₂ j μ) ∧
        ∀ᵐ m ∂(msgLaw G σ₁ ⊓ msgLaw G σ₂), postMean G β₁ m = postMean G β₂ m) :=
  uniformCounterexample.{0}
