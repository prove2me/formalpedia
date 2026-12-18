-- Prove2me | solution 1 for SellSuppInfo.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:10:38.476075+00:00
-- url     : https://prove2.me/submissions/b08d4e70-51ba-4064-885b-93e19a33f0d4

import Theorems.hex_62.hex_aa.Thm_SellSuppInfo_error_event_supplement
import Theorems.hex_e3.hex_4e.Thm_SellSuppInfo_value_vectors_compact_convex
import Definitions.hex_38.hex_55.Def_SellSuppInfo_TwoType
import Theorems.hex_90.hex_b5.Thm_SellSuppInfo_lemma_3
import Theorems.hex_99.hex_94.Thm_SellSuppInfo_value_bounds_endpoints
import Theorems.hex_73.hex_c5.Thm_SellSuppInfo_fTwo_zero

section

open Set SellSuppInfo

private theorem pair_of_family {Ω A : Type*} [Fintype Ω] [Fintype A]
    (D : DecisionProblem Ω A) (πL πH : Signal Ω) :
    IsCompact (valueSet D πL πH) ∧ Convex ℝ (valueSet D πL πH) := by
  let π : Bool → Signal Ω := fun b => if b then πH else πL
  have ⟨hc,hv⟩ := value_vectors_compact_convex D π
  let P : (Bool → ℝ) →ₗ[ℝ] ℝ × ℝ := (LinearMap.proj false).prod (LinearMap.proj true)
  have he : valueSet D πL πH = P '' range (fun σ => fun i => V D σ (π i)) := by
    ext p
    constructor
    · rintro ⟨σ,rfl⟩
      exact ⟨_,⟨σ,rfl⟩,rfl⟩
    · rintro ⟨_,⟨σ,rfl⟩,rfl⟩
      exact ⟨σ,rfl⟩
  rw [he]
  exact ⟨hc.image (P.continuous_of_finiteDimensional),hv.linear_image P⟩
end

section
open SellSuppInfo Set
variable {Ω A : Type*} [Fintype Ω] [Fintype A]

private theorem vertical {S : Set (ℝ × ℝ)} (hc : Convex ℝ S) {x a b c : ℝ}
    (ha : (x,a) ∈ S) (hb : (x,b) ∈ S) (hac : a ≤ c) (hcb : c ≤ b) : (x,c) ∈ S := by
  rcases eq_or_lt_of_le (hac.trans hcb) with e|hlt
  · rwa [show c = a by linarith]
  let t := (c-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hlt.le)
  have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
  have h := hc ha hb (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  convert h using 1
  ext <;> simp [t,sub_ne_zero.mpr hlt.ne'] <;> field_simp <;> ring

private theorem scalar (D : DecisionProblem Ω A) (πL πH : Signal Ω)
    (hHL : U D πH < U D πL) (hL : U D πL < Ubar D)
    (hcompact : IsCompact (valueSet D πL πH)) :
    (ConvexOn ℝ (Set.Icc 0 (Vbar D πL)) (fTwo D πL πH) ∧
      (∀ z ∈ Set.Icc 0 (Vbar D πL), ∃ σ : Signal Ω,
        V D σ πL = z ∧ V D σ πL ≤ V D σ πH ∧ V D σ πH = fTwo D πL πH z) ∧
      ∀ ρH : ℝ, 0 < ρH → ρH < 1 →
        (∃ z ∈ Set.Icc 0 (Vbar D πL), IsMaxOn (objective15 D πL πH ρH) (Set.Icc 0 (Vbar D πL)) z) ∧
        (∀ m : Menu2 Ω, IsOptimalMenu D πL πH ρH m →
          V D m.σL πL ∈ Set.Icc 0 (Vbar D πL) ∧
          IsMaxOn (objective15 D πL πH ρH) (Set.Icc 0 (Vbar D πL)) (V D m.σL πL) ∧
          revenue ρH m = ρH * Vbar D πH + objective15 D πL πH ρH (V D m.σL πL)) ∧
        (∀ z ∈ Set.Icc 0 (Vbar D πL),
          IsMaxOn (objective15 D πL πH ρH) (Set.Icc 0 (Vbar D πL)) z →
            ∃ m : Menu2 Ω, IsOptimalMenu D πL πH ρH m ∧ V D m.σL πL = z)) := by
  classical
  let B := Vbar D πL
  let H := Vbar D πH
  let S := valueSet D πL πH
  let Z := S ∩ {p : ℝ × ℝ | p.1 ≤ p.2}
  let f := fTwo D πL πH
  have hB : 0 < B := sub_pos.mpr hL
  have hBH : B ≤ H := sub_le_sub_left hHL.le _
  obtain ⟨bounds,hzero,htop⟩ := value_bounds_endpoints D πL πH
  have conv := lemma_3 D πL πH
  have hZ : IsCompact Z := hcompact.inter_right (isClosed_le continuous_fst continuous_snd)
  have chord (x) (hx : x ∈ Icc 0 B) :
      (x,(x/B)*H) ∈ Z ∧ (x/B)*H-x ≤ H-B := by
    let t := x/B
    have ht : 0 ≤ t := div_nonneg hx.1 hB.le
    have ht' : t ≤ 1 := (div_le_one hB).mpr hx.2
    have he : t*B = x := div_mul_cancel₀ _ hB.ne'
    have hm := conv hzero htop (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
    change ((1-t)*0+t*B,(1-t)*0+t*H) ∈ S at hm
    simp only [mul_zero,zero_add,he] at hm
    exact ⟨⟨hm,by change x ≤ t*H; nlinarith [mul_nonneg ht (sub_nonneg.mpr hBH)]⟩,
      by change t*H-x ≤ H-B; nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hBH)]⟩
  have rep {x y : ℝ} : (x,y) ∈ Z ↔ y ∈ fFeasibleValues D πL πH x := by
    constructor
    · rintro ⟨⟨σ,he⟩,hle⟩
      obtain ⟨hl,hh⟩ := Prod.mk.inj he
      exact ⟨σ,hl.symm,hl ▸ hh ▸ hle,hh.symm⟩
    · rintro ⟨σ,hl,hle,hh⟩
      exact ⟨⟨σ,by rw [hl,hh]⟩,show x ≤ y by linarith⟩
  have low {x y : ℝ} (h : (x,y) ∈ Z) : f x ≤ y :=
    csInf_le ⟨x,fun _ h' => (rep.mpr h').2⟩ (rep.mp h)
  have att (x) (hx : x ∈ Icc 0 B) : (x,f x) ∈ Z := by
    let K := Z ∩ {p | p.1 = x}
    have hk : IsCompact K := hZ.inter_right (isClosed_eq continuous_fst continuous_const)
    obtain ⟨p,⟨hp,hpx⟩,hmin⟩ := hk.exists_isMinOn
      (show K.Nonempty from ⟨_,(chord x hx).1,rfl⟩) continuous_snd.continuousOn
    obtain ⟨xx,y⟩ := p
    change xx = x at hpx
    subst xx
    have he : f x = y := le_antisymm (low hp) (le_csInf ⟨y,rep.mp hp⟩ (fun v hv =>
      hmin (show (x,v) ∈ K from ⟨rep.mpr hv,rfl⟩)))
    rwa [he]
  have cap (x) (hx : x ∈ Icc 0 B) : f x - x ≤ H-B :=
    (sub_le_sub_right (low (chord x hx).1) x).trans (chord x hx).2
  refine ⟨⟨convex_Icc ..,?_⟩,fun z hz => rep.mp (att z hz),?_⟩
  · intro x hx y hy a b ha hb hab
    have hh := conv (att x hx).1 (att y hy).1 ha hb hab
    apply low
    exact ⟨hh,add_le_add (mul_le_mul_of_nonneg_left (att x hx).2 ha)
      (mul_le_mul_of_nonneg_left (att y hy).2 hb)⟩
  · intro ρ hρ hρ'
    let R := objective15 D πL πH ρ
    let J := fun p : ℝ × ℝ => p.1 - ρ * p.2
    have hJ : Continuous J := continuous_fst.sub (continuous_const.mul continuous_snd)
    have coor (p : ℝ × ℝ) (hp : p ∈ S) : p.1 ∈ Icc 0 B := by
      obtain ⟨σ,rfl⟩ := hp
      exact bounds σ πL
    obtain ⟨p,hp,hm⟩ := hZ.exists_isMaxOn (show Z.Nonempty from ⟨(0,0),hzero,(le_refl (0 : ℝ))⟩) hJ.continuousOn
    have hmax : IsMaxOn R (Icc 0 B) p.1 := by
      intro x hx
      have h := hm (att x hx)
      change x - ρ*f x ≤ p.1 - ρ*p.2 at h
      exact h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (low hp) hρ.le) _)
    have global (m : Menu2 Ω) (hf : IsFeasible2 D πL πH m) :
        revenue ρ m ≤ ρ*H + R (V D m.σL πL) := by
      obtain ⟨ich,_,irh,irl⟩ := hf
      let x := V D m.σL πL
      let y := V D m.σL πH
      have hx := bounds m.σL πL
      have hy : (x,y) ∈ S := ⟨m.σL,rfl⟩
      have fullH := (bounds m.σH πH).2
      change V D m.σH πH ≤ H at fullH
      change y - m.tL ≤ V D m.σH πH - m.tH at ich
      change 0 ≤ x - m.tL at irl
      change ρ*m.tH+(1-ρ)*m.tL ≤ ρ*H + (x-ρ*f x)
      by_cases hxy : x ≤ y
      · have hfy := low (show (x,y) ∈ Z from ⟨hy,hxy⟩)
        nlinarith [mul_nonneg hρ.le (show 0 ≤ H - y + m.tL - m.tH by linarith),
          mul_nonneg hρ.le (sub_nonneg.mpr hfy)]
      · have hd := vertical conv hy (chord x hx).1.1 (le_of_not_ge hxy) (chord x hx).1.2
        have hfx := low (show (x,x) ∈ Z from ⟨hd,le_refl x⟩)
        nlinarith [mul_nonneg hρ.le (show 0 ≤ H-m.tH by linarith),
          mul_nonneg (sub_nonneg.mpr hρ'.le) irl,mul_nonneg hρ.le (sub_nonneg.mpr hfx)]
    have constructed (x) (hx : x ∈ Icc 0 B) :
        ∃ m : Menu2 Ω, IsFeasible2 D πL πH m ∧ V D m.σL πL = x ∧ revenue ρ m = ρ*H+R x := by
      obtain ⟨σ,hl,hle,hh⟩ := rep.mp (att x hx)
      obtain ⟨τ,hτ⟩ := htop
      obtain ⟨htl,hth⟩ := Prod.mk.inj hτ
      change B = _ at htl
      change H = _ at hth
      refine ⟨⟨τ,H-f x+x,σ,x⟩,?_,hl,?_⟩
      · change (V D τ πH - _ ≥ V D σ πH - x) ∧ (V D σ πL - x ≥ V D τ πL - _) ∧
            (V D τ πH - _ ≥ 0) ∧ (V D σ πL - x ≥ 0)
        rw [← htl,← hth,hl,hh]
        have hxle := (att x hx).2
        change x ≤ f x at hxle
        have hcap := cap x hx
        constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
      · change ρ*(H-f x+x)+(1-ρ)*x = ρ*H+(x-ρ*f x)
        ring
    refine ⟨⟨p.1,coor p hp.1,hmax⟩,?_,?_⟩
    · intro m hm
      have hx := bounds m.σL πL
      have upper := global m hm.1
      have dominates (x) (h : x ∈ Icc 0 B) : ρ*H+R x ≤ revenue ρ m := by
        obtain ⟨m',hf,_,he⟩ := constructed x h
        exact he ▸ hm.2 m' hf
      exact ⟨hx,fun x h => (show R x ≤ R (V D m.σL πL) by linarith only [dominates x h, upper]),le_antisymm upper (dominates _ hx)⟩
    · intro x hx hmax
      obtain ⟨m,hf,hx',he⟩ := constructed x hx
      exact ⟨m,⟨hf,fun m' hm' => (global m' hm').trans (he ▸ add_le_add (le_refl (ρ * H))
        (hmax (bounds m'.σL πL)))⟩,hx'⟩
end

section
open SellSuppInfo Filter Topology Set

private theorem derivative {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (πL πH : Signal Ω) (hL : U D πL < Ubar D)
    (hconv : ConvexOn ℝ (Icc 0 (Vbar D πL)) (fTwo D πL πH))
    (hatt : ∀ z ∈ Icc 0 (Vbar D πL), ∃ σ : Signal Ω,
      V D σ πL = z ∧ V D σ πL ≤ V D σ πH ∧ V D σ πH = fTwo D πL πH z) :
    Tendsto (fun z => (fTwo D πL πH z - fTwo D πL πH 0) / z) (𝓝[>] 0)
      (𝓝 (fRightDeriv0 D πL πH)) ∧
    ∀ ρ : ℝ, 0 < ρ →
      (IsMaxOn (objective15 D πL πH ρ) (Icc 0 (Vbar D πL)) 0 ↔ 1 ≤ ρ * fRightDeriv0 D πL πH) := by
  let B := Vbar D πL
  let f := fTwo D πL πH
  let q := fun z => (f z - f 0) / z
  let S := q '' Ioc 0 B
  have hB : 0 < B := sub_pos.mpr hL
  have hz : 0 ∈ Icc 0 B := ⟨le_rfl,hB.le⟩
  have ex : S.Nonempty := ⟨q B,B,⟨hB,le_rfl⟩,rfl⟩
  have one (x) (hx : x ∈ Ioc 0 B) : 1 ≤ q x := by
    obtain ⟨σ,h1,h2,h3⟩ := hatt x ⟨hx.1.le,hx.2⟩
    apply (le_div_iff₀ hx.1).2
    change 1 * x ≤ fTwo D πL πH x - fTwo D πL πH 0
    rw [fTwo_zero]; linarith
  have bd : BddBelow S := ⟨1,fun _ ⟨x,hx,he⟩ => he ▸ one x hx⟩
  have lower (x) (hx : x ∈ Ioc 0 B) : sInf S ≤ q x := csInf_le bd ⟨x,hx,rfl⟩
  constructor
  · apply tendsto_order.2
    constructor
    · intro l hl
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hB)] with x hx hxb
      exact hl.trans_le (lower x ⟨hx,hxb.le⟩)
    · intro u hu
      obtain ⟨_,⟨x,hx,rfl⟩,hxu⟩ := exists_lt_of_csInf_lt ex (show sInf S < u from hu)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx.1)] with y hy hyx
      have hh := hconv.secant_mono_aux2 hz (show x ∈ Icc 0 B from ⟨hx.1.le,hx.2⟩) hy hyx
      exact (by simpa only [sub_zero] using hh : q y ≤ q x) |>.trans_lt hxu
  · intro ρ hρ
    change IsMaxOn (objective15 D πL πH ρ) (Icc 0 B) 0 ↔ 1 ≤ ρ * sInf S
    constructor
    · intro hm
      rw [← div_le_iff₀' hρ]
      apply le_csInf ex
      rintro _ ⟨x,hx,rfl⟩
      have h := hm (show x ∈ Icc 0 B from ⟨hx.1.le,hx.2⟩)
      change x - ρ * f x ≤ 0 - ρ * f 0 at h
      change 1 / ρ ≤ (f x - f 0) / x
      rw [div_le_div_iff₀ hρ hx.1]; linarith
    · intro hd x hx
      rcases hx.1.eq_or_lt with he|hp
      · subst x; exact le_refl (objective15 D πL πH ρ 0)
      · have h := hd.trans (mul_le_mul_of_nonneg_left (lower x ⟨hp,hx.2⟩) hρ.le)
        change 1 ≤ ρ * ((f x - f 0) / x) at h
        rw [← mul_div_assoc,le_div_iff₀ hp] at h
        change x - ρ * f x ≤ 0 - ρ * f 0
        linarith
end

open SellSuppInfo Filter Topology Set

theorem solution {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (πL πH : Signal Ω) (hHL : U D πH < U D πL) (hL : U D πL < Ubar D) :
    -- (i)
    (ConvexOn ℝ (Set.Icc 0 (Vbar D πL)) (fTwo D πL πH) ∧
      (∀ z ∈ Set.Icc 0 (Vbar D πL), ∃ σ : Signal Ω,
        V D σ πL = z ∧ V D σ πL ≤ V D σ πH ∧ V D σ πH = fTwo D πL πH z) ∧
      ∀ ρH : ℝ, 0 < ρH → ρH < 1 →
        (∃ z ∈ Set.Icc 0 (Vbar D πL), IsMaxOn (objective15 D πL πH ρH) (Set.Icc 0 (Vbar D πL)) z) ∧
        (∀ m : Menu2 Ω, IsOptimalMenu D πL πH ρH m →
          V D m.σL πL ∈ Set.Icc 0 (Vbar D πL) ∧
          IsMaxOn (objective15 D πL πH ρH) (Set.Icc 0 (Vbar D πL)) (V D m.σL πL) ∧
          revenue ρH m = ρH * Vbar D πH + objective15 D πL πH ρH (V D m.σL πL)) ∧
        (∀ z ∈ Set.Icc 0 (Vbar D πL),
          IsMaxOn (objective15 D πL πH ρH) (Set.Icc 0 (Vbar D πL)) z →
            ∃ m : Menu2 Ω, IsOptimalMenu D πL πH ρH m ∧ V D m.σL πL = z)) ∧
    -- (ii)
    (Tendsto (fun z => (fTwo D πL πH z - fTwo D πL πH 0) / z) (𝓝[>] 0)
        (𝓝 (fRightDeriv0 D πL πH)) ∧
      ∀ ρH : ℝ, 0 < ρH → ρH < 1 →
        (ExclusionOptimal D πL πH ρH ↔ 1 ≤ ρH * fRightDeriv0 D πL πH)) ∧
    -- (iii)
    (∀ a : Set (Ω × unitInterval) → A, IsInterimSelection D a →
      (∃ ω : Ω, ∃ sL ∈ πL.msgs, ∃ sH ∈ πH.msgs,
        0 < condProb (sL ∩ sH) ω ∧ a sL ≠ D.aStar ω ∧
        ∀ b : A, b ≠ D.aStar ω → payoffAt D sH b < payoffAt D sH (D.aStar ω)) →
      ∀ ρH : ℝ, 0 < ρH → ρH < 1 →
        ∀ m : Menu2 Ω, IsOptimalMenu D πL πH ρH m → 0 < V D m.σL πL)  := by
  have hi := scalar D πL πH hHL hL (pair_of_family D πL πH).1
  have hd := derivative D πL πH hL hi.1 hi.2.1
  refine ⟨hi,⟨hd.1,?_⟩,?_⟩
  · intro ρ hρ hρ'
    rw [← hd.2 ρ hρ]
    obtain ⟨_,hm,hz⟩ := hi.2.2 ρ hρ hρ'
    constructor
    · rintro ⟨m,hopt,he⟩
      simpa only [he] using (hm m hopt).2.1
    · intro h
      exact hz 0 ⟨le_rfl,(sub_pos.mpr hL).le⟩ h
  · intro a ha ⟨ω,sL,hsL,sH,hsH,hp,hw,hr⟩ ρ hρ hρ' m hopt
    obtain ⟨σ,hv,hzero⟩ := error_event_supplement D πL πH a ha ω sL hsL sH hsH hp hw hr
    obtain ⟨bounds,_,τ,ht⟩ := value_bounds_endpoints D πL πH
    obtain ⟨htL,htH⟩ := Prod.mk.inj ht
    by_contra! hn
    have hB : Vbar D πL ≤ Vbar D πH := sub_le_sub_left hHL.le _
    let m' : Menu2 Ω := ⟨τ,Vbar D πH,σ,V D σ πL⟩
    have hf : IsFeasible2 D πL πH m' := by
      dsimp [m',IsFeasible2]
      rw [← htL,← htH,hzero]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    have hl := hopt.1.2.2.2
    have hh := hopt.1.2.2.1
    have hmax := hopt.2 m' hf
    have hl' : m.tL ≤ 0 := by linarith
    have hh' : m.tH ≤ Vbar D πH := by linarith [(bounds m.σH πH).2]
    have ht := mul_le_mul_of_nonneg_left hh' hρ.le
    have ht' := mul_lt_mul_of_pos_left (lt_of_le_of_lt hl' hv) (sub_pos.mpr hρ')
    change ρ * Vbar D πH + (1-ρ)*V D σ πL ≤ ρ*m.tH + (1-ρ)*m.tL at hmax
    linarith
