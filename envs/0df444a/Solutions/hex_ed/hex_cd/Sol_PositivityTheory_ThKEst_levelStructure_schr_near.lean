-- Prove2me | solution 1 for PositivityTheory.ThKEst.levelStructure.schr_near
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:26:22.863483+00:00
-- url     : https://prove2.me/submissions/a99f3f3d-f9d3-406d-9847-6e727f937afb

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_42.hex_7d.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LevelA
import Definitions.hex_33.hex_81.Def_Development_WeilBound_ThetaLifts_FrameEstimates_Parity
import Definitions.hex_b7.hex_42.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LinearIndependentOfNotMem
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
import Definitions.hex_a8.hex_92.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SchrAddPt
import Theorems.hex_2f.hex_f9.Thm_PositivityTheory_ThKEst_levelStructure_lc_fin
import Theorems.hex_ea.hex_b9.Thm_PositivityTheory_ThKF0_Grow_Fi_eventually_fix
import Theorems.hex_80.hex_ee.Thm_PositivityTheory_ThKF0_Grow_Fi_dot_snd
import Theorems.hex_cf.hex_19.Thm_PositivityTheory_ThKF0_Grow_Fi_dot_fst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKEst.levelStructure
open LatticeQuotientMeasure PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Fi
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem finiteAdeleIdempotentOfF_mul_self (a : AF F) : e0 F * a = ((0, a.2) : Ainf F × Af F) := Prod.ext (zero_mul a.1) (one_mul a.2)

theorem int_mul {a b : Af F} (ha : Int' a) (hb : Int' b) : Int' (a * b) := fun v => mul_mem (ha v) (hb v)

theorem int_add {a b : Af F} (ha : Int' a) (hb : Int' b) : Int' (a + b) := fun v => add_mem (ha v) (hb v)

theorem int_neg {a : Af F} (ha : Int' a) : Int' (-a) := fun v => neg_mem (ha v)

theorem int_zero : Int' (0 : Af F) := fun _ => zero_mem _

theorem int_sum {ι : Type} (s : Finset ι) {a : ι → Af F} (ha : ∀ i, Int' (a i)) : Int' (∑ i ∈ s, a i) :=
  Finset.sum_induction _ _ (fun _ _ => int_add) int_zero fun i _ => ha i

theorem schr_add_pt (ψ : AddChar (AF F) ℂ) (w δ : Pt F κ) (Φ : (κ → AF F) → ℂ) :
    schr ψ (w + δ) Φ = ψ (⅟(2 : AF F) * (δ.1 ⬝ᵥ w.2 - w.1 ⬝ᵥ δ.2)) • schr ψ w (schr ψ δ Φ) := by
  funext x
  simp only [schr, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  rw [← mul_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_assoc x]
  congr 2
  simp only [dotProduct_add, add_dotProduct]
  linear_combination (w.1 ⬝ᵥ δ.2) * invOf_mul_self (2 : AF F)

theorem fst_zero {a : AF F} (h : e0 F * a = a) : a.1 = 0 := by
  rw [← h, finiteAdeleIdempotentOfF_mul_self]

theorem fix_near {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) {g : (κ → Af F) → ℂ} (hg : g ∈ SB (κ → Af F)) :
    ∀ᶠ u in 𝓝 (0 : Pt F κ), e0 F • u = u → ∀ f, schr ψ u (pureA F f g) = pureA F f g := by
  have hc : Continuous fun u : Pt F κ => ((fun i => (u.1 i).2, fun i => (u.2 i).2) : (κ → Af F) × (κ → Af F)) :=
    (continuous_pi fun i => continuous_snd.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (continuous_pi fun i => continuous_snd.comp ((continuous_apply i).comp continuous_snd))
  have h := (hc.tendsto 0).eventually
    (eventually_fix _ (lc_fin hψ) ψ.map_zero_eq_one (⅟(2 : AF F)).2 hg)
  filter_upwards [h] with u key hu f
  funext x
  have h1 : ∀ i, (u.1 i).1 = 0 := fun i => fst_zero (congrFun (congrArg Prod.fst hu) i)
  have h2 : ∀ i, (u.2 i).1 = 0 := fun i => fst_zero (congrFun (congrArg Prod.snd hu) i)
  have p : ψ (x ⬝ᵥ u.2 + ⅟(2 : AF F) * (u.1 ⬝ᵥ u.2)) = ψ ((0, ((fun i => (x i).2) ⬝ᵥ fun i => (u.2 i).2) +
      (⅟(2 : AF F)).2 * ((fun i => (u.1 i).2) ⬝ᵥ fun i => (u.2 i).2)) : Ainf F × Af F) := by
    rw [← dot_snd, ← dot_snd]
    refine congrArg ψ (Prod.ext ?_ rfl)
    change (x ⬝ᵥ u.2).1 + (⅟(2 : AF F)).1 * (u.1 ⬝ᵥ u.2).1 = 0
    rw [dot_fst _ _ h2, dot_fst _ _ h2, mul_zero, add_zero]
  have q : (fun i => InfiniteAdeleRing.ringEquiv_mixedSpace F ((x + u.1) i).1) =
      fun i => InfiniteAdeleRing.ringEquiv_mixedSpace F (x i).1 := by
    funext i
    change InfiniteAdeleRing.ringEquiv_mixedSpace F ((x i).1 + (u.1 i).1) = _
    rw [h1 i, add_zero]
  simp only [schr, pureA]
  rw [p, q, mul_left_comm]
  exact congrArg _ (key fun i => (x i).2)

theorem solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) {g : (κ → Af F) → ℂ} (hg : g ∈ SB (κ → Af F))
    {K : Set (Pt F κ)} (hK : IsCompact K) : ∀ᶠ δ in 𝓝 (0 : Pt F κ), e0 F • δ = δ → ∀ c ∈ K, ∀ w, e0 F • w = e0 F • c →
      ∀ f, schr ψ (w + δ) (pureA F f g) = schr ψ w (pureA F f g)  := by
  have h1 : ∀ᶠ δ in 𝓝 (0 : Pt F κ), ∀ c ∈ K, ψ (e0 F * (⅟(2 : AF F) * (δ.1 ⬝ᵥ c.2 - c.1 ⬝ᵥ δ.2))) = 1 := by
    refine hK.eventually_forall_of_forall_eventually fun c _ => ?_
    have hc : Continuous fun z : Pt F κ × Pt F κ => ⅟(2 : AF F) * (z.1.1 ⬝ᵥ z.2.2 - z.2.1 ⬝ᵥ z.1.2) := by
      unfold dotProduct; fun_prop
    filter_upwards [((lc_fin hψ).comp_continuous (continuous_snd.comp hc)).eventually_eq (0, c)] with z hz
    rw [finiteAdeleIdempotentOfF_mul_self]
    refine hz.trans ?_
    simp only [Function.comp, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_zero, sub_zero, mul_zero]
    exact ψ.map_zero_eq_one
  filter_upwards [h1, fix_near hψ hg] with δ h1 h2 hδ c hc w hw f
  have e : ⅟(2 : AF F) * (δ.1 ⬝ᵥ w.2 - w.1 ⬝ᵥ δ.2) = e0 F * (⅟(2 : AF F) * (δ.1 ⬝ᵥ c.2 - c.1 ⬝ᵥ δ.2)) := by
    have a1 : e0 F • δ.1 = δ.1 := congrArg Prod.fst hδ
    have a2 : e0 F • δ.2 = δ.2 := congrArg Prod.snd hδ
    have b1 : e0 F • w.1 = e0 F • c.1 := congrArg Prod.fst hw
    have b2 : e0 F • w.2 = e0 F • c.2 := congrArg Prod.snd hw
    have c1 : δ.1 ⬝ᵥ w.2 = e0 F * (δ.1 ⬝ᵥ c.2) := by
      conv_lhs => rw [← a1, smul_dotProduct, ← dotProduct_smul, b2, dotProduct_smul, smul_eq_mul]
    have c2 : w.1 ⬝ᵥ δ.2 = e0 F * (c.1 ⬝ᵥ δ.2) := by
      conv_lhs => rw [← a2, dotProduct_smul, ← smul_dotProduct, b1, smul_dotProduct, smul_eq_mul]
    rw [c1, c2]; ring
  rw [schr_add_pt, h2 hδ f, e, h1 c hc, one_smul]

