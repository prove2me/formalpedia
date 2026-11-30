-- Prove2me | solution 1 for CondConvexRisk.Representation.robust_representation_tfae
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:39:26.498494+00:00
-- url     : https://prove2.me/submissions/bd7fcb3a-bf07-4b59-b55d-1f370b73da7b

import Mathlib
import Definitions.hex_c9.hex_40.Def_CondConvexRisk_Representation_EssSup
import Definitions.hex_21.hex_34.Def_CondConvexRisk_Representation_CondConvexRiskMeasure
import Definitions.hex_c8.hex_88.Def_CondConvexRisk_Representation_Representable
import Definitions.hex_cb.hex_8d.Def_CondConvexRisk_Representation_UncondConvexRisk
import Theorems.hex_56.hex_f4.Thm_CondConvexRisk_Representation_follmer_schied_representation
import Theorems.hex_0d.hex_50.Thm_CondConvexRisk_Representation_essSup_exists
import Theorems.hex_fb.hex_d8.Thm_CondConvexRisk_Representation_reprFamily_minimalPenalty_le
import Theorems.hex_19.hex_9b.Thm_CondConvexRisk_Representation_mem_PG_of_minPenalty0_lt_top
import Theorems.hex_60.hex_c3.Thm_CondConvexRisk_Representation_penaltyFamily_upwardDirected
import Theorems.hex_34.hex_1e.Thm_CondConvexRisk_Representation_expectation_minimalPenalty_eq
import Theorems.hex_f3.hex_b9.Thm_CondConvexRisk_Representation_continuousFromAbove_of_representable

open MeasureTheory Filter Topology

namespace CondConvexRisk.Representation.AuxMain

open CondConvexRisk.Representation

lemma rho0_isConvex {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ρ : (Ω → ℝ) → Ω → ℝ) (hρ : IsCondConvexRiskMeasure m P ρ) :
    IsConvexRiskMeasure P (fun X => ∫ ω, ρ X ω ∂P) where
  ae_congr X Y hX hY hXY := integral_congr_ae (hρ.ae_congr X Y hX hY hXY)
  monotone X Y hX hY hXY := integral_mono_ae ((hρ.memLp Y hY).integrable le_top)
    ((hρ.memLp X hX).integrable le_top) (hρ.monotone X Y hX hY hXY)
  cash X c hX := by
    have h := hρ.translation X (fun _ => c) hX (memLp_const c) stronglyMeasurable_const
    rw [integral_congr_ae h]
    change ∫ ω, (ρ X ω - c) ∂P = _
    rw [integral_sub ((hρ.memLp X hX).integrable le_top) (integrable_const c)]
    simp
  convex X Y t hX hY ht0 ht1 := by
    have h := hρ.convex X Y (fun _ => t) hX hY stronglyMeasurable_const
      (Eventually.of_forall fun _ => ⟨ht0, ht1⟩)
    have heq : (fun _ : Ω => t) * X + (1 - fun _ : Ω => t) * Y = t • X + (1 - t) • Y := by
      funext ω; simp [Pi.smul_apply, smul_eq_mul]
    rw [heq] at h
    have hXY : MemLp (t • X + (1 - t) • Y) ⊤ P := (hX.const_smul t).add (hY.const_smul (1 - t))
    have iX := (hρ.memLp X hX).integrable le_top
    have iY := (hρ.memLp Y hY).integrable le_top
    calc ∫ ω, ρ (t • X + (1 - t) • Y) ω ∂P
        ≤ ∫ ω, (((fun _ => t) * ρ X + (1 - fun _ => t) * ρ Y : Ω → ℝ) ω) ∂P :=
          integral_mono_ae ((hρ.memLp _ hXY).integrable le_top)
            ((iX.const_mul t).add (iY.const_mul (1 - t))) h
      _ = t * ∫ ω, ρ X ω ∂P + (1 - t) * ∫ ω, ρ Y ω ∂P := by
          change ∫ ω, (t * ρ X ω + (1 - t) * ρ Y ω) ∂P = _
          rw [integral_add (iX.const_mul t) (iY.const_mul (1 - t)), integral_const_mul,
            integral_const_mul]

lemma rho0_cont {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ρ : (Ω → ℝ) → Ω → ℝ) (hρ : IsCondConvexRiskMeasure m P ρ)
    (hc : IsContinuousFromAbove P ρ) :
    IsContinuousFromAbove₀ P (fun X => ∫ ω, ρ X ω ∂P) := by
  intro X Y hX hY hconv
  have hae := hc X Y hX hY hconv
  have hYle : ∀ n, Y ≤ᵐ[P] X n := fun n => by
    filter_upwards [hconv] with ω h using h.1.le_of_tendsto h.2 n
  have hle : ∀ n k, n ≤ k → X k ≤ᵐ[P] X n := fun n k hnk => by
    filter_upwards [hconv] with ω h using h.1 hnk
  have hint : ∀ Z, MemLp Z ⊤ P → Integrable (ρ Z) P := fun Z hZ =>
    (hρ.memLp Z hZ).integrable le_top
  refine ⟨fun n k hnk => integral_mono_ae (hint _ (hX n)) (hint _ (hX k))
    (hρ.monotone _ _ (hX k) (hX n) (hle n k hnk)), ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun ω => |ρ (X 0) ω| + |ρ Y ω|)
    (fun n => (hint _ (hX n)).aestronglyMeasurable)
    ((hint _ (hX 0)).abs.add (hint _ hY).abs) (fun n => ?_) ?_
  · filter_upwards [hρ.monotone _ _ (hX n) (hX 0) (hle 0 n (Nat.zero_le n)),
      hρ.monotone _ _ hY (hX n) (hYle n)] with ω h1 h2
    rw [Real.norm_eq_abs]
    exact (abs_le_max_abs_abs h1 h2).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  · filter_upwards [hae] with ω h using h.2

lemma isEssSup_congr {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {F : ι → Ω → EReal} {Z Z' : Ω → EReal}
    (h : IsEssSup P F Z) (hZ : Z' =ᵐ[P] Z) : IsEssSup P F Z' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1.congr hZ.symm, fun i => (h2 i).trans_eq hZ.symm,
    fun W hW hFW => hZ.trans_le (h3 W hW hFW)⟩

lemma penaltyFamily_measurable {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ρ : (Ω → ℝ) → Ω → ℝ) (hρ : IsCondConvexRiskMeasure m P ρ)
    (Q : PG m P) (X : LInf P) : Measurable[m] (penaltyFamily m P ρ Q X) := by
  have h1 : Measurable[m] (Q.1[X.1|m]) := stronglyMeasurable_condExp.measurable
  have h2 : Measurable[m] (ρ X.1) := (hρ.stronglyMeasurable X.1 X.2).measurable
  exact measurable_coe_real_ereal.comp (h1.neg.sub h2)

lemma exists_alpha {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (ρ : (Ω → ℝ) → Ω → ℝ) (hρ : IsCondConvexRiskMeasure m P ρ) (Q : PG m P) :
    ∃ a : Ω → ENNReal, Measurable[m] a ∧
      IsEssSup P (penaltyFamily m P ρ Q) (fun ω => (a ω : EReal)) := by
  set F := penaltyFamily m P ρ Q with hFdef
  have hFm : ∀ X, Measurable[m] (F X) := penaltyFamily_measurable m P ρ hρ Q
  have hF : ∀ X, AEMeasurable (F X) P := fun X => ((hFm X).mono hm le_rfl).aemeasurable
  obtain ⟨⟨Z, hZ⟩, -, hdir⟩ := essSup_exists P F hF
  have h0mem : MemLp (0 : Ω → ℝ) ⊤ P := MemLp.zero
  obtain ⟨s, hs⟩ := hdir ⟨⟨0, h0mem⟩⟩ (penaltyFamily_upwardDirected m P hm ρ hρ Q) Z hZ
  set V : Ω → EReal := fun ω => ⨆ n, F (s n) ω with hVdef
  have hVm : Measurable[m] V := Measurable.iSup (fun n => hFm (s n))
  have hVZ : V =ᵐ[P] Z := by
    filter_upwards [hs] with ω h
    exact tendsto_nhds_unique (tendsto_atTop_iSup h.1) h.2
  have h0 : ∀ᵐ ω ∂P, F ⟨0, h0mem⟩ ω = 0 := by
    filter_upwards [hρ.map_zero] with ω h
    simp only [hFdef, penaltyFamily, condExp_zero, Pi.zero_apply, neg_zero, h, sub_zero,
      EReal.coe_zero]
  have hV0 : ∀ᵐ ω ∂P, 0 ≤ V ω := by
    filter_upwards [h0, hZ.2.1 ⟨0, h0mem⟩, hVZ] with ω h1 h2 h3
    rw [h3, ← h1]; exact h2
  refine ⟨fun ω => (V ω).toENNReal, measurable_ereal_toENNReal.comp hVm, ?_⟩
  apply isEssSup_congr P hZ
  filter_upwards [hV0, hVZ] with ω h1 h2
  rw [EReal.coe_toENNReal h1, h2]

lemma key_bound (a b : ℝ) (e : ENNReal) (he : e ≠ ⊤) (W : EReal)
    (hW : ((-b : ℝ) : EReal) - (e : EReal) ≤ W) :
    ((a : EReal) - W).toENNReal ≤ ENNReal.ofReal (a + b + e.toReal) := by
  rw [← EReal.coe_ennreal_toReal he, ← EReal.coe_sub] at hW
  calc ((a : EReal) - W).toENNReal
      ≤ ((a : EReal) - ((-b - e.toReal : ℝ) : EReal)).toENNReal :=
        EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl hW)
    _ = ENNReal.ofReal (a + b + e.toReal) := by
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal]; congr 1; ring

lemma nonneg_of_le (a b : ℝ) (e : ENNReal) (he : e ≠ ⊤)
    (h : ((-b : ℝ) : EReal) - (e : EReal) ≤ (a : EReal)) : 0 ≤ a + b + e.toReal := by
  rw [← EReal.coe_ennreal_toReal he, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
  linarith

lemma le_of_toENNReal_sub_eq_zero (a : ℝ) (W : EReal)
    (h : ((a : EReal) - W).toENNReal = 0) : (a : EReal) ≤ W := by
  rw [EReal.toENNReal_eq_zero_iff] at h
  induction W using EReal.rec with
  | bot => simp at h
  | coe w =>
    rw [← EReal.coe_sub] at h
    have : a - w ≤ 0 := by exact_mod_cast h
    exact_mod_cast (by linarith : a ≤ w)
  | top => exact le_top

lemma rho_le_of_upper {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (ρ : (Ω → ℝ) → Ω → ℝ) (hρ : IsCondConvexRiskMeasure m P ρ)
    (hc : IsContinuousFromAbove P ρ) (α : PG m P → Ω → ENNReal)
    (hαm : ∀ Q, Measurable[m] (α Q)) (hα : IsMinimalPenalty m P ρ α)
    (X : Ω → ℝ) (hX : MemLp X ⊤ P) (W : Ω → EReal) (hW : AEMeasurable W P)
    (hFW : ∀ Q, reprFamily m P α X Q ≤ᵐ[P] W) :
    (fun ω => (ρ X ω : EReal)) ≤ᵐ[P] W := by
  have hFS := follmer_schied_representation P (fun X => ∫ ω, ρ X ω ∂P)
    (rho0_isConvex m P ρ hρ) (rho0_cont m P ρ hρ hc) X hX
  have hρXm : Measurable (ρ X) := (hρ.stronglyMeasurable X hX).measurable.mono hm le_rfl
  have iρX : Integrable (ρ X) P := (hρ.memLp X hX).integrable le_top
  set D : Ω → ENNReal := fun ω => ((ρ X ω : EReal) - W ω).toENNReal with hDdef
  have hDm : AEMeasurable D P := by
    have : D = fun ω => ((ρ X ω : EReal) + -W ω).toENNReal := by
      funext ω; simp [hDdef, sub_eq_add_neg]
    rw [this]
    exact ((measurable_coe_real_ereal.comp hρXm).aemeasurable.add hW.neg).ereal_toENNReal
  have hbound : ∀ ε : ℝ, 0 < ε → ∫⁻ ω, D ω ∂P ≤ ENNReal.ofReal ε := by
    intro ε hε
    have hlt : ((∫ ω, ρ X ω ∂P - ε : ℝ) : EReal) <
        ⨆ Q : {Q : Measure Ω // IsProbabilityMeasure Q ∧ Q ≪ P},
          ((-(∫ ω, X ω ∂Q.1) : ℝ) : EReal) - minPenalty₀ P (fun X => ∫ ω, ρ X ω ∂P) Q.1 := by
      rw [← hFS]; exact_mod_cast (by linarith : ∫ ω, ρ X ω ∂P - ε < ∫ ω, ρ X ω ∂P)
    obtain ⟨⟨Q, hQp, hQac⟩, hQ⟩ := lt_iSup_iff.1 hlt
    have := hQp
    have hfin : minPenalty₀ P (fun X => ∫ ω, ρ X ω ∂P) Q < ⊤ := by
      by_contra h
      rw [not_lt, top_le_iff] at h
      simp only [h, EReal.sub_top] at hQ
      exact (not_lt_bot hQ)
    have hPG := mem_PG_of_minPenalty0_lt_top m P hm ρ hρ Q hQac hfin
    let Q' : PG m P := ⟨Q, hQp, hQac, hPG⟩
    obtain ⟨-, hexp⟩ := expectation_minimalPenalty_eq m P hm ρ hρ Q'
      (fun ω => (α Q' ω : EReal)) (hα Q')
    have hneg : negExpectation P (fun ω => (α Q' ω : EReal)) = 0 := by
      unfold negExpectation
      have : ∀ ω, (-((α Q' ω : ENNReal) : EReal)).toENNReal = 0 := fun ω =>
        EReal.toENNReal_eq_zero_iff.2 (EReal.neg_le_zero.2 (EReal.coe_ennreal_nonneg _))
      simp only [this, lintegral_zero]
    have hlin : ((∫⁻ ω, α Q' ω ∂P : ENNReal) : EReal) =
        minPenalty₀ P (fun X => ∫ ω, ρ X ω ∂P) Q := by
      rw [← hexp]
      unfold expectation
      rw [hneg]
      simp [posExpectation, EReal.toENNReal_coe]
    have hαmeas : Measurable (α Q') := (hαm Q').mono hm le_rfl
    have hA_ne_top : ∫⁻ ω, α Q' ω ∂P ≠ ⊤ := by
      intro h; rw [h] at hlin; rw [← hlin] at hfin; simp at hfin
    have hαfin : ∀ᵐ ω ∂P, α Q' ω < ⊤ := ae_lt_top' hαmeas.aemeasurable hA_ne_top
    -- trim identity
    have htrim : Q.trim hm = P.trim hm := by
      refine @Measure.ext _ m _ _ fun s hs => ?_
      rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs, hPG s hs]
    have hcondInt : Integrable (Q[X|m]) P := by
      apply integrable_of_integrable_trim hm
      rw [← htrim]
      exact integrable_condExp.trim hm stronglyMeasurable_condExp
    have hcondEq : ∫ ω, (Q[X|m]) ω ∂P = ∫ ω, X ω ∂Q := by
      rw [integral_trim hm stronglyMeasurable_condExp, ← htrim,
        ← integral_trim hm stronglyMeasurable_condExp, integral_condExp hm]
    have iα : Integrable (fun ω => (α Q' ω).toReal) P :=
      integrable_toReal_of_lintegral_ne_top hαmeas.aemeasurable hA_ne_top
    set f : Ω → ℝ := fun ω => ρ X ω + (Q[X|m]) ω + (α Q' ω).toReal with hfdef
    have hf_int : Integrable f P := (iρX.add hcondInt).add iα
    have hle := (reprFamily_minimalPenalty_le m P hm ρ hρ α hα X hX).1 Q'
    have hf_nn : 0 ≤ᵐ[P] f := by
      filter_upwards [hle, hαfin] with ω h1 h2
      simp only [reprFamily] at h1
      exact nonneg_of_le _ _ _ h2.ne h1
    have hDle : D ≤ᵐ[P] fun ω => ENNReal.ofReal (f ω) := by
      filter_upwards [hFW Q', hαfin] with ω h1 h2
      simp only [reprFamily] at h1
      exact key_bound _ _ _ h2.ne _ h1
    have hintf : ∫ ω, f ω ∂P =
        ∫ ω, ρ X ω ∂P + ∫ ω, X ω ∂Q + (∫⁻ ω, α Q' ω ∂P).toReal := by
      rw [hfdef, integral_add (f := fun ω => ρ X ω + (Q[X|m]) ω) (iρX.add hcondInt) iα,
        integral_add iρX hcondInt, hcondEq,
        integral_toReal hαmeas.aemeasurable hαfin]
    rw [← hlin, ← EReal.coe_ennreal_toReal hA_ne_top, ← EReal.coe_sub,
      EReal.coe_lt_coe_iff] at hQ
    calc ∫⁻ ω, D ω ∂P ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := lintegral_mono_ae hDle
      _ = ENNReal.ofReal (∫ ω, f ω ∂P) := (ofReal_integral_eq_lintegral_ofReal hf_int hf_nn).symm
      _ ≤ ENNReal.ofReal ε := by
          apply ENNReal.ofReal_le_ofReal
          rw [hintf]; linarith
  have hD0 : ∫⁻ ω, D ω ∂P = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (zero_le)
    rw [zero_add]
    simpa using hbound ε hε
  have hDae := (lintegral_eq_zero_iff' hDm).1 hD0
  filter_upwards [hDae] with ω h
  exact le_of_toENNReal_sub_eq_zero _ _ h

lemma a_to_c {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (ρ : (Ω → ℝ) → Ω → ℝ) (hρ : IsCondConvexRiskMeasure m P ρ)
    (hc : IsContinuousFromAbove P ρ) :
    ∃ α : PG m P → Ω → ENNReal, IsMinimalPenalty m P ρ α ∧ IsPenaltyFor m P ρ α := by
  choose α hαm hα using exists_alpha m P hm ρ hρ
  refine ⟨α, hα, hαm, fun X hX => ⟨?_, (reprFamily_minimalPenalty_le m P hm ρ hρ α hα X hX).1,
    fun W hW hFW => rho_le_of_upper m P hm ρ hρ hc α hαm hα X hX W hW hFW⟩⟩
  exact (measurable_coe_real_ereal.comp
    ((hρ.stronglyMeasurable X hX).measurable.mono hm le_rfl)).aemeasurable

end CondConvexRisk.Representation.AuxMain

open CondConvexRisk.Representation

theorem solution {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (ρ : (Ω → ℝ) → Ω → ℝ) (hρ : IsCondConvexRiskMeasure m P ρ) :
    List.TFAE
      [IsContinuousFromAbove P ρ,
       IsRepresentable m P ρ,
       ∃ α : PG m P → Ω → ENNReal,
         IsMinimalPenalty m P ρ α ∧ IsPenaltyFor m P ρ α] := by
  tfae_have 1 → 3 := fun hc => AuxMain.a_to_c m P hm ρ hρ hc
  tfae_have 3 → 2 := fun ⟨α, _, h⟩ => ⟨α, h⟩
  tfae_have 2 → 1 := fun h => continuousFromAbove_of_representable m P hm ρ hρ h
  tfae_finish
