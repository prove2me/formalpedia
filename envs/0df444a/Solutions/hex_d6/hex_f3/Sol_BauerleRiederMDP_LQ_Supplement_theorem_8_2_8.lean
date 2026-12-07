-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_8_2_8
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:07:34.95767+00:00
-- url     : https://prove2.me/submissions/6e234f8a-7be5-4863-9f8b-e31161981690

import Mathlib
import Definitions.hex_29.hex_4d.Def_MDPFinance_PDMDP_Core
import Definitions.hex_f9.hex_b5.Def_MDPFinance_Contracting_Model
import Definitions.hex_a2.hex_07.Def_MDPFinance_Contracting_Bounding
import Definitions.hex_7a.hex_28.Def_BauerleRiederMDP_PDMDP_RelaxedControl
import Definitions.hex_ba.hex_33.Def_BauerleRiederMDP_PDMDP_ControlFn
import Definitions.hex_bd.hex_66.Def_BauerleRiederMDP_PDMDP_Model
import Definitions.hex_83.hex_9d.Def_BauerleRiederMDP_PDMDP_DecisionRule
import Definitions.hex_f7.hex_d0.Def_BauerleRiederMDP_PDMDP_JumpModel
import Definitions.hex_e2.hex_7f.Def_BauerleRiederMDP_PDMDP_JumpModel_Vinf
import Definitions.hex_a6.hex_e3.Def_BauerleRiederMDP_PDMDP_StageModel
import Definitions.hex_0c.hex_b1.Def_BauerleRiederMDP_PDMDP_JumpModel_relaxedStage
import Definitions.hex_bb.hex_e3.Def_BauerleRiederMDP_LQ_Supplement_PDIsBounding

open MeasureTheory ProbabilityTheory Filter Topology
open BauerleRiederMDP.PDMDP
open MDPFinance.Contracting (IBb)

open BauerleRiederMDP
open BauerleRiederMDP.LQ
open BauerleRiederMDP.LQ.Supplement

/-- **Theorem 8.2.8 (Verification Theorem)** (Bäuerle & Rieder, *Markov Decision Processes with
Applications to Finance* (2011), Theorem 8.2.8, p.255, PDF 266, HJB equation (8.8) and feedback
control (8.9), p.255). Let a Piecewise Deterministic Markov Decision Process be given with a
bounding function `b`, `α_b < 1` and `𝔼^π_x[e^{−βt} b(X_t)] → 0` for `t → ∞` for all `π`, `x`.
Suppose that `v ∈ C¹(E) ∩ IB_b` is a solution of the HJB equation
`sup_{u ∈ U} {A v(x, u) + r(x, u)} = β v(x)`, `x ∈ E`, with the generator
`A v(x, u) = μ(x, u) v_x + λ ∫ (v(y) − v(x)) Q(dy|x, u)`, and that `f*` is a maximizer of the HJB
equation and defines a state process `(X*_t)`. Then `v = V_∞` and `π*_t := f*(X*_{t−})` is an
optimal Markov policy (in feedback form).

**Formalization Note.** The model is the published `PDMDP.Model` (`E` a Borel subset of `ℝ^d`).
`α_b` is the published `alphaB` of the embedded model with relaxed controls (as in the published
Theorem 8.2.6), the discrete-time modulus. `v ∈ C¹(E)`: `v` is the restriction to `E` of a
function `v : ℝ^d → ℝ` that is continuously differentiable on an open set `O ⊇ E`, and `v_x` is its
derivative; `v|_E ∈ IB_b` (measurable, `|v| ≤ c b`). Transversality is required for all Markov
policies and all `x`. "`f*` defines a state process" (8.9): for every post-jump state `z` there is a
solution `ψ(z, ·)` in `E` of `dx_t = μ(x_t, f*(x_t)) dt`, `x_0 = z`, jointly measurable through
`f*`; the policy `π*` applies after each jump `T_n` the control function
`s ↦ f*(ψ(Z_n, s))`, so `π*_t = f*(X*_{t−})`. Optimality is `V_{π*} = V_∞` on `E`, `V_∞` the
published supremum (8.3) over Markov policies. -/
theorem solution {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} {U : Type*}
    [MeasurableSpace U] (M : Model E U) (b : E → ℝ) (hb : PDIsBounding M.toJumpModel b)
    (hα : M.relaxedStage.alphaB b < 1)
    (htrans : ∀ (π : ℕ → DecisionRule E U) (x : E),
      Tendsto (fun t : ℝ => ∫⁻ ω, ENNReal.ofReal (Real.exp (-M.β * t) * b (M.X π ω t)) ∂(M.law π x))
        atTop (𝓝 0))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (O : Set (EuclideanSpace ℝ (Fin d))) (hO : IsOpen O)
    (hEO : E ⊆ O) (hv : ContDiffOn ℝ 1 v O) (hvb : (fun x : E => v x) ∈ IBb b)
    (hHJB : ∀ x : E, (⨆ u : U, ((fderiv ℝ v x (M.μ (x, u)) +
        M.lam * ∫ y, (v y - v x) ∂(M.Q (x, u)) + M.r (x, u) : ℝ) : EReal)) =
      ((M.β * v x : ℝ) : EReal))
    (fstar : E → U) (hfstar_meas : Measurable fstar)
    (hfstar : ∀ (x : E) (u : U),
      fderiv ℝ v x (M.μ (x, u)) + M.lam * ∫ y, (v y - v x) ∂(M.Q (x, u)) + M.r (x, u) ≤
        fderiv ℝ v x (M.μ (x, fstar x)) + M.lam * ∫ y, (v y - v x) ∂(M.Q (x, fstar x)) +
          M.r (x, fstar x))
    (ψ : E → ℝ → E) (hψ : Measurable fun p : ℝ × E => fstar (ψ p.2 p.1))
    (hψsol : ∀ z : E,
      IsRelaxedSolution M.μ
        (DecisionRule.control (⟨fun p : ℝ × E => fstar (ψ p.2 p.1), hψ⟩ : DecisionRule E U)
          z).toRelaxed z (ψ z)) :
    (∀ x : E, ((v x : ℝ) : EReal) = M.Vinf x) ∧
      ∀ x : E, M.Vpi (fun _ => (⟨fun p : ℝ × E => fstar (ψ p.2 p.1), hψ⟩ : DecisionRule E U)) x =
        M.Vinf x := by
          set_option maxHeartbeats 4000000 in
          classical
          have L_ereal : ∀ (μ : Measure (ℕ → ℝ × E)) (f : (ℕ → ℝ × E) → ℝ) (hf : Integrable f μ),    MDPFinance.PDMDP.erealIntegral μ (fun a => ((f a : ℝ) : EReal)) = ((∫ a, f a ∂μ : ℝ) : EReal) := by
            clear * - 
            intro μ f hf
            unfold MDPFinance.PDMDP.erealIntegral
            have h1 : ∀ x : ℝ, (((x : ℝ) : EReal) ⊔ 0).toENNReal = ENNReal.ofReal x := by
              intro x
              rcases le_total x 0 with hx | hx
              · rw [max_eq_right (by exact_mod_cast hx : (x:EReal) ≤ 0), EReal.toENNReal_zero, ENNReal.ofReal_of_nonpos hx]
              · rw [max_eq_left (by exact_mod_cast hx : (0:EReal) ≤ x), EReal.real_coe_toENNReal]
            have h2 : ∀ a, ((-((f a : ℝ) : EReal)) ⊔ 0).toENNReal = ENNReal.ofReal (-f a) := by
              intro a
              rw [← EReal.coe_neg, h1]
            simp only [h1, h2]
            rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
            have hA : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≠ ⊤ := hf.lintegral_lt_top.ne
            have hB : ∫⁻ a, ENNReal.ofReal (-f a) ∂μ ≠ ⊤ := hf.neg.lintegral_lt_top.ne
            rw [← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hB, ← EReal.coe_neg, ← EReal.coe_add, sub_eq_add_neg]
          have L_ereal' : ∀ (μ : Measure ℝ) (f : ℝ → ℝ) (hf : Integrable f μ),    MDPFinance.PDMDP.erealIntegral μ (fun a => ((f a : ℝ) : EReal)) = ((∫ a, f a ∂μ : ℝ) : EReal) := by
            clear * - 
            intro μ f hf
            unfold MDPFinance.PDMDP.erealIntegral
            have h1 : ∀ x : ℝ, (((x : ℝ) : EReal) ⊔ 0).toENNReal = ENNReal.ofReal x := by
              intro x
              rcases le_total x 0 with hx | hx
              · rw [max_eq_right (by exact_mod_cast hx : (x:EReal) ≤ 0), EReal.toENNReal_zero, ENNReal.ofReal_of_nonpos hx]
              · rw [max_eq_left (by exact_mod_cast hx : (0:EReal) ≤ x), EReal.real_coe_toENNReal]
            have h2 : ∀ a, ((-((f a : ℝ) : EReal)) ⊔ 0).toENNReal = ENNReal.ofReal (-f a) := by
              intro a
              rw [← EReal.coe_neg, h1]
            simp only [h1, h2]
            rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
            have hA : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≠ ⊤ := hf.lintegral_lt_top.ne
            have hB : ∫⁻ a, ENNReal.ofReal (-f a) ∂μ ≠ ⊤ := hf.neg.lintegral_lt_top.ne
            rw [← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hB, ← EReal.coe_neg, ← EReal.coe_add, sub_eq_add_neg]
          have L_lawPair : ∀ (M : Model E U) (π : ℕ → DecisionRule E U) (x : E) (k : ℕ),    (M.law π x).map (fun ω => (ω k, ω (k + 1))) =
              ((M.law π x).map (fun ω => ω k)) ⊗ₘ (M.step (π k)) := by
            clear * - 
            intro M π x k
            set κ' : (n : ℕ) → Kernel (Π _ : Finset.Iic n, ℝ × E) (ℝ × E) := fun n =>
              (M.step (π n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩)
                (measurable_pi_apply _) with hκ'
            have hlaw : M.law π x = Kernel.traj (X := fun _ => ℝ × E) κ' 0 (fun _ => ((0 : ℝ), x)) := rfl
            set x₀ : Π _ : Finset.Iic 0, ℝ × E := fun _ => ((0 : ℝ), x) with hx₀
            set ν := Kernel.partialTraj (X := fun _ => ℝ × E) κ' 0 k x₀ with hν
            have hk : k ∈ Finset.Iic k := Finset.mem_Iic.2 le_rfl
            have hk1 : k ∈ Finset.Iic (k + 1) := Finset.mem_Iic.2 (Nat.le_succ k)
            have hk2 : k + 1 ∈ Finset.Iic (k + 1) := Finset.mem_Iic.2 le_rfl
            let g : (Π _ : Finset.Iic (k + 1), ℝ × E) → (ℝ × E) × (ℝ × E) := fun y => (y ⟨k, hk1⟩, y ⟨k + 1, hk2⟩)
            have hg : Measurable g := by fun_prop
            have hfac : (fun ω : ℕ → ℝ × E => (ω k, ω (k + 1))) = g ∘ Preorder.frestrictLe (k + 1) := rfl
            have hfac2 : (fun ω : ℕ → ℝ × E => ω k) =
                (fun y : Π _ : Finset.Iic k, ℝ × E => y ⟨k, hk⟩) ∘ Preorder.frestrictLe k := rfl
            have hL : (M.law π x).map (fun ω => (ω k, ω (k + 1))) =
                (ν.bind ⇑(Kernel.partialTraj (X := fun _ => ℝ × E) κ' k (k + 1))).map g := by
              rw [hlaw, hfac, ← Measure.map_map hg (Preorder.measurable_frestrictLe _),
                Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_succ_eq_comp (Nat.zero_le k),
                Kernel.comp_apply]
            have hR : (M.law π x).map (fun ω => ω k) = ν.map (fun y : Π _ : Finset.Iic k, ℝ × E => y ⟨k, hk⟩) := by
              rw [hlaw, hfac2, ← Measure.map_map (measurable_pi_apply (X := fun _ : Finset.Iic k => ℝ × E) ⟨k, hk⟩) (Preorder.measurable_frestrictLe _),
                Kernel.traj_map_frestrictLe_apply]
            rw [hL, hR]
            ext s hs
            rw [Measure.map_apply hg hs, Measure.bind_apply (hg hs) (Kernel.aemeasurable _),
              Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (by fun_prop)]
            refine lintegral_congr fun h => ?_
            have hP := (MeasurableEquiv.piSingleton (X := fun _ => ℝ × E) k).measurable
            have hI := (_root_.measurable_IicProdIoc (X := fun _ => ℝ × E) (m := k) (n := k + 1))
            rw [Kernel.partialTraj_succ_self, Kernel.map_apply _ hI, Kernel.prod_apply,
              Kernel.id_apply, Measure.dirac_prod, Measure.map_map hI measurable_prodMk_left,
              Kernel.map_apply _ hP, Measure.map_map (hI.comp measurable_prodMk_left) hP,
              Measure.map_apply ((hI.comp measurable_prodMk_left).comp hP) (hg hs), Kernel.comap_apply]
            congr 1
            ext y
            simp [g, _root_.IicProdIoc, MeasurableEquiv.piSingleton]
          have L_law0 : ∀ (M : Model E U) (π : ℕ → DecisionRule E U) (x : E),    IsProbabilityMeasure (M.law π x) ∧ ∀ᵐ ω ∂(M.law π x), ω 0 = ((0 : ℝ), x) := by
            clear * - 
            intro M π x
            set κ' : (n : ℕ) → Kernel (Π _ : Finset.Iic n, ℝ × E) (ℝ × E) := fun n =>
              (M.step (π n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩)
                (measurable_pi_apply _) with hκ'
            have hlaw : M.law π x = Kernel.traj (X := fun _ => ℝ × E) κ' 0 (fun _ => ((0 : ℝ), x)) := rfl
            refine ⟨by rw [hlaw]; infer_instance, ?_⟩
            have h0 : (0 : ℕ) ∈ Finset.Iic 0 := Finset.mem_Iic.2 le_rfl
            have hfac2 : (fun ω : ℕ → ℝ × E => ω 0) =
                (fun y : Π _ : Finset.Iic 0, ℝ × E => y ⟨0, h0⟩) ∘ Preorder.frestrictLe 0 := rfl
            have hR : (M.law π x).map (fun ω => ω 0) = Measure.dirac ((0 : ℝ), x) := by
              rw [hlaw, hfac2, ← Measure.map_map (measurable_pi_apply (X := fun _ : Finset.Iic 0 => ℝ × E) ⟨0, h0⟩)
                (Preorder.measurable_frestrictLe _), Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self,
                Kernel.id_apply, Measure.map_dirac' (measurable_pi_apply (X := fun _ : Finset.Iic 0 => ℝ × E) ⟨0, h0⟩)]
            have hae : ∀ᵐ y ∂((M.law π x).map (fun ω => ω 0)), y = ((0 : ℝ), x) := by
              rw [hR, ae_dirac_eq]
              exact Filter.eventually_pure.2 rfl
            exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable hae
          have L_step : ∀ (M : Model E U) (f : DecisionRule E U) (p : ℝ × E) (h : ℝ × E → ENNReal) (hh : Measurable h),    ∫⁻ y, h y ∂(M.step f p) =
              ∫⁻ s, ∫⁻ z', h (p.1 + s, z') ∂(M.Q (M.jumpPoint f (p, s))) ∂(expMeasure M.lam) := by
            clear * - 
            intro M f p h hh
            unfold JumpModel.step jumpStep
            rw [Kernel.lintegral_map _ (by fun_prop) _ hh, Kernel.lintegral_prod _ _ _ (by fun_prop)]
            simp only [Kernel.id_apply, lintegral_dirac]
            have := isProbabilityMeasure_expMeasure M.lam_pos
            rw [Kernel.lintegral_compProd _ _ _ (by fun_prop)]
            simp only [Kernel.const_apply, Kernel.comap_apply]
          have L_good : ∀ (M : Model E U) (π : ℕ → DecisionRule E U) (x : E),    ∀ᵐ ω ∂(M.law π x), ω 0 = ((0 : ℝ), x) ∧ StrictMono (fun k => (ω k).1) ∧
              Tendsto (fun k => (ω k).1) atTop atTop := by
            clear * - L_law0 L_lawPair L_step
            intro M π x
            obtain ⟨hP, h0⟩ := L_law0 M π x
            have hlam := M.lam_pos
            have : IsProbabilityMeasure (expMeasure M.lam) := isProbabilityMeasure_expMeasure hlam
            have key : ∀ (k : ℕ) (h : (ℝ × E) × (ℝ × E) → ENNReal), Measurable h →
                ∫⁻ ω, h (ω k, ω (k+1)) ∂(M.law π x) =
                  ∫⁻ ω, ∫⁻ s, ∫⁻ z', h (ω k, ((ω k).1 + s, z')) ∂(M.Q (M.jumpPoint (π k) (ω k, s)))
                    ∂(expMeasure M.lam) ∂(M.law π x) := by
              intro k h hh
              have hm : Measurable (fun ω : ℕ → ℝ × E => (ω k, ω (k+1))) :=
                (measurable_pi_apply k).prodMk (measurable_pi_apply (k+1))
              rw [← lintegral_map hh hm, L_lawPair M π x k, Measure.lintegral_compProd hh,
                lintegral_map hh.lintegral_kernel_prod_right' (measurable_pi_apply k)]
              congr 1; funext ω
              exact L_step M (π k) (ω k) (fun y => h (ω k, y)) (hh.comp measurable_prodMk_left)
            have hIic : expMeasure M.lam (Set.Iic 0) = 0 := by
              have := cdf_expMeasure_eq hlam 0
              rw [cdf_eq_real] at this
              simp at this
              exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 this
            have hpos : ∀ᵐ s ∂(expMeasure M.lam), 0 < s := by
              rw [ae_iff]; convert hIic using 2; ext s; simp
            have hmono : ∀ k, ∀ᵐ ω ∂(M.law π x), (ω k).1 < (ω (k+1)).1 := by
              intro k
              rw [ae_iff]
              simp only [not_lt]
              have hS : MeasurableSet {q : (ℝ × E) × (ℝ × E) | q.2.1 ≤ q.1.1} :=
                measurableSet_le (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)
              have hm : Measurable (fun ω : ℕ → ℝ × E => (ω k, ω (k+1))) :=
                (measurable_pi_apply k).prodMk (measurable_pi_apply (k+1))
              have e1 : (M.law π x) {ω | (ω (k+1)).1 ≤ (ω k).1} =
                  ∫⁻ ω, {q : (ℝ × E) × (ℝ × E) | q.2.1 ≤ q.1.1}.indicator 1 (ω k, ω (k+1)) ∂(M.law π x) := by
                change (M.law π x) ((fun ω : ℕ → ℝ × E => (ω k, ω (k+1))) ⁻¹' {q : (ℝ × E) × (ℝ × E) | q.2.1 ≤ q.1.1}) = _
                rw [← lintegral_indicator_one (hS.preimage hm)]
                congr 1
              rw [e1, key k _ (measurable_one.indicator hS)]
              refine (lintegral_congr (fun ω => ?_)).trans lintegral_zero
              refine (lintegral_congr_ae (hpos.mono fun s hs => ?_)).trans lintegral_zero
              refine (lintegral_congr (fun z => ?_)).trans lintegral_zero
              rw [Set.indicator_apply, if_neg]
              show ¬ ((ω k).1 + s ≤ (ω k).1); linarith
            have hq : ∫⁻ s, ENNReal.ofReal (Real.exp (-s)) ∂(expMeasure M.lam) =
                ENNReal.ofReal (M.lam / (M.lam + 1)) := by
              have hpt : ∀ s, exponentialPDF M.lam s * ENNReal.ofReal (Real.exp (-s)) =
                  ENNReal.ofReal (M.lam / (M.lam + 1)) * exponentialPDF (M.lam + 1) s := by
                intro s
                rcases le_or_gt 0 s with hs | hs
                · rw [exponentialPDF_of_nonneg hs, exponentialPDF_of_nonneg hs,
                    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  rw [mul_assoc, ← Real.exp_add]
                  field_simp
                  ring_nf
                · rw [exponentialPDF_of_neg hs, exponentialPDF_of_neg hs]; simp
              unfold expMeasure gammaMeasure
              rw [lintegral_withDensity_eq_lintegral_mul _
                (show Measurable (gammaPDF 1 M.lam) from (measurable_gammaPDFReal 1 M.lam).ennreal_ofReal)
                (show Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-s)) from
                  (Real.measurable_exp.comp measurable_neg).ennreal_ofReal)]
              simp only [Pi.mul_apply]
              rw [show (fun s => gammaPDF 1 M.lam s * ENNReal.ofReal (Real.exp (-s))) =
                  fun s => ENNReal.ofReal (M.lam / (M.lam + 1)) * exponentialPDF (M.lam + 1) s from
                  funext hpt]
              rw [lintegral_const_mul _ (show Measurable (exponentialPDF (M.lam + 1)) from
                  (measurable_exponentialPDFReal _).ennreal_ofReal),
                lintegral_exponentialPDF_eq_one (by linarith), mul_one]
            set q := ENNReal.ofReal (M.lam / (M.lam + 1)) with hqdef
            have hq1 : q < 1 := by
              rw [hqdef, ENNReal.ofReal_lt_one]; exact (div_lt_one (by linarith)).2 (by linarith)
            have hmeasT : ∀ k, Measurable (fun ω : ℕ → ℝ × E => ENNReal.ofReal (Real.exp (-(ω k).1))) := by
              intro k
              exact (Real.measurable_exp.comp ((measurable_pi_apply k).fst.neg)).ennreal_ofReal
            have hrec : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(ω (k+1)).1)) ∂(M.law π x) =
                q * ∫⁻ ω, ENNReal.ofReal (Real.exp (-(ω k).1)) ∂(M.law π x) := by
              intro k
              have := key k (fun q => ENNReal.ofReal (Real.exp (-q.2.1)))
                ((Real.measurable_exp.comp (measurable_snd.fst.neg)).ennreal_ofReal)
              simp only at this
              rw [this, ← lintegral_const_mul _ (hmeasT k)]
              congr 1; funext ω
              have h1 : ∀ s, ∫⁻ z', ENNReal.ofReal (Real.exp (-((ω k).1 + s)))
                  ∂(M.Q (M.jumpPoint (π k) (ω k, s))) =
                  ENNReal.ofReal (Real.exp (-(ω k).1)) * ENNReal.ofReal (Real.exp (-s)) := by
                intro s
                rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
                  ← Real.exp_add]
                congr 2; ring
              simp_rw [h1]
              rw [lintegral_const_mul _ (show Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-s)) from
                  (Real.measurable_exp.comp measurable_neg).ennreal_ofReal), hq,
                mul_comm]
            have hak : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(ω k).1)) ∂(M.law π x) = q ^ k := by
              intro k
              induction k with
              | zero =>
                rw [pow_zero, lintegral_congr_ae (g := fun _ => 1) (h0.mono fun ω hω => by simp [hω]),
                  lintegral_const, measure_univ, mul_one]
              | succ k ih => rw [hrec, ih, pow_succ, mul_comm]
            have hsum : ∫⁻ ω, ∑' k, ENNReal.ofReal (Real.exp (-(ω k).1)) ∂(M.law π x) ≠ ⊤ := by
              rw [lintegral_tsum (fun k => (hmeasT k).aemeasurable)]
              simp_rw [hak]
              rw [ENNReal.tsum_geometric]
              exact ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hq1).ne'
            have hfin := ae_lt_top (Measurable.ennreal_tsum hmeasT) hsum
            filter_upwards [h0, ae_all_iff.2 hmono, hfin] with ω h0ω hmω hfω
            refine ⟨h0ω, strictMono_nat_of_lt_succ hmω, ?_⟩
            have t1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfω.ne
            have t2 : Tendsto (fun k => Real.exp (-(ω k).1)) atTop (𝓝 0) := by
              have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t1
              simpa [Function.comp_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using this
            refine tendsto_atTop.2 fun b => ?_
            filter_upwards [t2.eventually (gt_mem_nhds (Real.exp_pos (-b)))] with k hk
            have := Real.exp_lt_exp.1 hk
            linarith
          have L_det : ∀ (M : Model E U) (b : E → ℝ) (hb : PDIsBounding M.toJumpModel b) (v : EuclideanSpace ℝ (Fin d) → ℝ) (O : Set (EuclideanSpace ℝ (Fin d))) (hO : IsOpen O) (hEO : E ⊆ O) (hv : ContDiffOn ℝ 1 v O) (hvb : (fun x : E => v x) ∈ IBb b) (hle : ∀ (x : E) (u : U), fderiv ℝ v x (M.μ (x, u)) + M.lam * ∫ y, (v y - v x) ∂(M.Q (x, u)) + M.r (x, u) ≤ M.β * v x) (f : DecisionRule E U) (z : E),    IntegrableOn (fun s => Real.exp (-(M.lam + M.β) * s) *
                (M.r (M.flow (f.control z).toRelaxed z s, f.1 (s, z)) +
                  M.lam * ∫ y, v y ∂(M.Q (M.flow (f.control z).toRelaxed z s, f.1 (s, z))))) (Set.Ioi 0) ∧
            (∫ s in Set.Ioi 0, Real.exp (-(M.lam + M.β) * s) *
                (M.r (M.flow (f.control z).toRelaxed z s, f.1 (s, z)) +
                  M.lam * ∫ y, v y ∂(M.Q (M.flow (f.control z).toRelaxed z s, f.1 (s, z))))) ≤ v z ∧
            ((∀ s, 0 ≤ s → fderiv ℝ v (M.flow (f.control z).toRelaxed z s)
                (M.μ (M.flow (f.control z).toRelaxed z s, f.1 (s, z))) +
                M.lam * ∫ y, (v y - v (M.flow (f.control z).toRelaxed z s))
                  ∂(M.Q (M.flow (f.control z).toRelaxed z s, f.1 (s, z))) +
                M.r (M.flow (f.control z).toRelaxed z s, f.1 (s, z)) =
                M.β * v (M.flow (f.control z).toRelaxed z s)) →
              (∫ s in Set.Ioi 0, Real.exp (-(M.lam + M.β) * s) *
                (M.r (M.flow (f.control z).toRelaxed z s, f.1 (s, z)) +
                  M.lam * ∫ y, v y ∂(M.Q (M.flow (f.control z).toRelaxed z s, f.1 (s, z))))) = v z) := by
            clear * - 
            intro M b hb v O hO hEO hv hvb hle f z
            set φ : ℝ → E := M.flow (f.control z).toRelaxed z with hφdef
            have hsol := M.flow_solves (f.control z).toRelaxed z
            rw [← hφdef] at hsol
            have hαm : Measurable (fun s : ℝ => f.1 (s, z)) := f.2.comp (measurable_id.prodMk measurable_const)
            have hφc : Continuous φ := hsol.continuous
            have hφm : Measurable φ := hφc.measurable
            set D : ℝ → EuclideanSpace ℝ (Fin d) := fun s => M.μ (φ s, f.1 (s, z)) with hD
            have hdirac : ∀ s, ∫ u, M.μ (φ s, u) ∂((f.control z).toRelaxed.1 s) = D s := by
              intro s
              have hsm : StronglyMeasurable (fun u => M.μ (φ s, u)) :=
                (M.μ_measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
              simp only [ControlFn.toRelaxed, Kernel.deterministic_apply]
              rw [integral_dirac' _ _ hsm]
              rfl
            have hDint : ∀ t, 0 ≤ t → IntervalIntegrable D volume 0 t := by
              intro t ht
              have := hsol.intervalIntegrable t ht
              simp only [hdirac] at this
              exact this
            have hγ : ∀ t, 0 ≤ t → ((φ t : E) : EuclideanSpace ℝ (Fin d)) = (z : EuclideanSpace ℝ (Fin d)) + ∫ s in (0:ℝ)..t, D s := by
              intro t ht
              have := hsol.solves t ht
              simp only [hdirac] at this
              exact this
            have hφ0 : φ 0 = z := hsol.nonpos 0 le_rfl
            obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hflow⟩ := hb
            obtain ⟨hvm, cv, hcv, hvbd⟩ := hvb
            have hQint : ∀ (x : E) (u : U), Integrable (fun y : E => v y) (M.Q (x, u)) ∧
                |∫ y, v y ∂(M.Q (x, u))| ≤ cv * cQ * b x := by
              intro x u
              have hlin : ∫⁻ y, ENNReal.ofReal |v y| ∂(M.Q (x, u)) ≤ ENNReal.ofReal (cv * cQ * b x) := by
                calc ∫⁻ y, ENNReal.ofReal |v y| ∂(M.Q (x, u))
                    ≤ ∫⁻ y, ENNReal.ofReal cv * ENNReal.ofReal (b y) ∂(M.Q (x, u)) := by
                      apply lintegral_mono; intro y
                      simp only; rw [← ENNReal.ofReal_mul hcv]; exact ENNReal.ofReal_le_ofReal (hvbd y)
                  _ = ENNReal.ofReal cv * ∫⁻ y, ENNReal.ofReal (b y) ∂(M.Q (x, u)) :=
                      lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hbm)
                  _ ≤ ENNReal.ofReal cv * ENNReal.ofReal (cQ * b x) := by gcongr; exact hQ x u
                  _ = _ := by rw [← ENNReal.ofReal_mul hcv, mul_assoc]
              have hint : Integrable (fun y : E => v y) (M.Q (x, u)) := by
                refine ⟨hvm.aestronglyMeasurable, ?_⟩
                unfold HasFiniteIntegral
                simp_rw [Real.enorm_eq_ofReal_abs]
                exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
              refine ⟨hint, ?_⟩
              have h1 := norm_integral_le_lintegral_norm (fun y : E => v y) (μ := M.Q (x, u))
              simp only [Real.norm_eq_abs] at h1
              refine h1.trans ?_
              have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
              rwa [ENNReal.toReal_ofReal (by have := hb0 x; positivity)] at h2
            set c : ℝ := M.lam + M.β with hc
            have hlam := M.lam_pos
            -- HJB along the path
            have hHJB : ∀ s, fderiv ℝ v (φ s) (D s) - c * v (φ s) ≤
                -(M.r (φ s, f.1 (s, z)) + M.lam * ∫ y, v y ∂(M.Q (φ s, f.1 (s, z)))) := by
              intro s
              have h := hle (φ s) (f.1 (s, z))
              have hi := (hQint (φ s) (f.1 (s, z))).1
              rw [integral_sub hi (integrable_const _)] at h
              simp only [integral_const, probReal_univ, one_smul] at h
              simp only [hD, hc]
              linarith
            have hHJBeq : (∀ s, 0 ≤ s → fderiv ℝ v (φ s)
                  (M.μ (φ s, f.1 (s, z))) +
                  M.lam * ∫ y, (v y - v (φ s)) ∂(M.Q (φ s, f.1 (s, z))) +
                  M.r (φ s, f.1 (s, z)) = M.β * v (φ s)) → ∀ s, 0 ≤ s →
                fderiv ℝ v (φ s) (D s) - c * v (φ s) =
                -(M.r (φ s, f.1 (s, z)) + M.lam * ∫ y, v y ∂(M.Q (φ s, f.1 (s, z)))) := by
              intro hE s hs
              have h := hE s hs
              have hi := (hQint (φ s) (f.1 (s, z))).1
              rw [integral_sub hi (integrable_const _)] at h
              simp only [integral_const, probReal_univ, one_smul] at h
              simp only [hD, hc]
              linarith
            -- integrability of the bound
            have hB0int : IntegrableOn (fun s => Real.exp (-c * s) * b (φ s)) (Set.Ioi 0) := by
              have h := hflow z (f.control z).toRelaxed
              rw [← hφdef] at h
              have hfin : ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-c * t) * b (φ t)) < ⊤ := by
                by_contra hcon
                rw [not_lt, top_le_iff] at hcon
                rw [hcon, ENNReal.mul_top (by simpa using hlam)] at h
                exact absurd h (by simp)
              refine ⟨((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
                (hbm.comp hφm)).aestronglyMeasurable, ?_⟩
              rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s => by have := hb0 (φ s); positivity)]
              exact hfin
            have hFm : Measurable (fun p : E × U => ∫ y, v y ∂(M.Q p)) :=
              ((hvm.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
                (κ := M.Q) (f := fun q : (E × U) × E => v q.2)).measurable
            have hgm : Measurable (fun s => Real.exp (-c * s) *
                  (M.r (φ s, f.1 (s, z)) + M.lam * ∫ y, v y ∂(M.Q (φ s, f.1 (s, z))))) := by
              refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul ?_
              exact (M.r_measurable.comp (hφm.prodMk hαm)).add
                (measurable_const.mul (hFm.comp (hφm.prodMk hαm)))
            have hgint : IntegrableOn (fun s => Real.exp (-c * s) *
                  (M.r (φ s, f.1 (s, z)) + M.lam * ∫ y, v y ∂(M.Q (φ s, f.1 (s, z))))) (Set.Ioi 0) := by
              refine Integrable.mono' (hB0int.const_mul (cr + M.lam * (cv * cQ))) hgm.aestronglyMeasurable
                (ae_of_all _ fun s => ?_)
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have h1 := hr (φ s) (f.1 (s, z))
              have h2 := (hQint (φ s) (f.1 (s, z))).2
              have h3 : |M.r (φ s, f.1 (s, z)) + M.lam * ∫ y, v y ∂(M.Q (φ s, f.1 (s, z)))| ≤
                  (cr + M.lam * (cv * cQ)) * b (φ s) := by
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_of_pos hlam]
                have := mul_le_mul_of_nonneg_left h2 hlam.le
                nlinarith
              have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-c * s)).le
              linarith
            have hvloc : LocallyLipschitzOn O v := by
              intro x hx
              obtain ⟨K, t, ht, hK⟩ := (hv.contDiffAt (hO.mem_nhds hx)).exists_lipschitzOnWith
              exact ⟨K, t, nhdsWithin_le_nhds ht, hK⟩
            have hγc : Continuous (fun s => ((φ s : E) : EuclideanSpace ℝ (Fin d))) :=
              continuous_subtype_val.comp hφc
            have hFTC : ∀ T, 0 ≤ T →
                IntervalIntegrable (fun s => Real.exp (-c * s) * (fderiv ℝ v (φ s) (D s) - c * v (φ s)))
                  volume 0 T ∧
                ∫ s in (0:ℝ)..T, Real.exp (-c * s) * (fderiv ℝ v (φ s) (D s) - c * v (φ s)) =
                  Real.exp (-c * T) * v (φ T) - v z := by
              intro T hT
              have hKc : IsCompact ((fun s => ((φ s : E) : EuclideanSpace ℝ (Fin d))) '' Set.Icc 0 T) :=
                isCompact_Icc.image hγc
              have hKO : ((fun s => ((φ s : E) : EuclideanSpace ℝ (Fin d))) '' Set.Icc 0 T) ⊆ O := by
                rintro _ ⟨s, -, rfl⟩; exact hEO (φ s).2
              obtain ⟨L, hL⟩ := (hvloc.mono hKO).exists_lipschitzOnWith_of_compact hKc
              have hG : AbsolutelyContinuousOnInterval (fun x => ∫ s in (0:ℝ)..x, ‖D s‖) 0 T :=
                (hDint T hT).norm.absolutelyContinuousOnInterval_intervalIntegral (by simp [hT])
              have hdist : ∀ a ∈ Set.uIcc 0 T, ∀ b' ∈ Set.uIcc 0 T,
                  dist (v (φ a)) (v (φ b')) ≤ (L : ℝ) * dist (∫ s in (0:ℝ)..a, ‖D s‖) (∫ s in (0:ℝ)..b', ‖D s‖) := by
                intro a ha b' hb'
                rw [Set.uIcc_of_le hT] at ha hb'
                refine (hL.dist_le_mul _ ⟨a, ha, rfl⟩ _ ⟨b', hb', rfl⟩).trans ?_
                gcongr
                simp only; rw [dist_eq_norm, dist_eq_norm, hγ a ha.1, hγ b' hb'.1, add_sub_add_left_eq_sub,
                  intervalIntegral.integral_interval_sub_left (hDint a ha.1) (hDint b' hb'.1),
                  intervalIntegral.integral_interval_sub_left (hDint a ha.1).norm (hDint b' hb'.1).norm,
                  Real.norm_eq_abs]
                exact intervalIntegral.norm_integral_le_abs_integral_norm
              have hvγ : AbsolutelyContinuousOnInterval (fun s => v (φ s)) 0 T := by
                rw [absolutelyContinuousOnInterval_iff] at hG ⊢
                intro ε hε
                obtain ⟨δ, hδ, hδ'⟩ := hG (ε / (L + 1)) (by positivity)
                refine ⟨δ, hδ, fun P hP hPs => ?_⟩
                have h1 := hδ' P hP hPs
                have hS : 0 ≤ ∑ i ∈ Finset.range P.1, dist (∫ s in (0:ℝ)..(P.2 i).1, ‖D s‖)
                    (∫ s in (0:ℝ)..(P.2 i).2, ‖D s‖) := Finset.sum_nonneg fun _ _ => dist_nonneg
                calc ∑ i ∈ Finset.range P.1, dist (v (φ (P.2 i).1)) (v (φ (P.2 i).2))
                    ≤ ∑ i ∈ Finset.range P.1, (L : ℝ) * dist (∫ s in (0:ℝ)..(P.2 i).1, ‖D s‖)
                      (∫ s in (0:ℝ)..(P.2 i).2, ‖D s‖) :=
                      Finset.sum_le_sum fun i hi => hdist _ (hP.1 i hi).1 _ (hP.1 i hi).2
                  _ = (L : ℝ) * ∑ i ∈ Finset.range P.1, dist (∫ s in (0:ℝ)..(P.2 i).1, ‖D s‖)
                      (∫ s in (0:ℝ)..(P.2 i).2, ‖D s‖) := (Finset.mul_sum _ _ _).symm
                  _ < ε := by
                      have hL0 : (0:ℝ) ≤ L := L.2
                      have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0:ℝ) < L + 1)
                      rw [mul_div_cancel₀ _ (by positivity)] at h2
                      nlinarith
              have hexp : AbsolutelyContinuousOnInterval (fun s => Real.exp (-c * s)) 0 T :=
                ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
              have hW := hexp.fun_mul hvγ
              have hderiv : ∀ᵐ s, s ∈ Set.uIoc (0:ℝ) T → deriv (fun s => Real.exp (-c * s) * v (φ s)) s =
                  Real.exp (-c * s) * (fderiv ℝ v (φ s) (D s) - c * v (φ s)) := by
                filter_upwards [(hDint T hT).ae_hasDerivAt_integral] with s hs hsI
                rw [Set.uIoc_of_le hT] at hsI
                have hsI' : s ∈ Set.uIcc 0 T := by rw [Set.uIcc_of_le hT]; exact Set.Ioc_subset_Icc_self hsI
                have h1 := (hs hsI' 0 (by simp)).const_add (z : EuclideanSpace ℝ (Fin d))
                have h2 : HasDerivAt (fun s => ((φ s : E) : EuclideanSpace ℝ (Fin d))) (D s) s := by
                  refine h1.congr_of_eventuallyEq ?_
                  filter_upwards [Ioi_mem_nhds hsI.1] with x hx
                  exact hγ x (le_of_lt hx)
                have hvd : HasFDerivAt v (fderiv ℝ v (φ s)) (φ s) :=
                  ((hv.differentiableOn one_ne_zero _ (hEO (φ s).2)).differentiableAt
                    (hO.mem_nhds (hEO (φ s).2))).hasFDerivAt
                have h3 := hvd.comp_hasDerivAt s h2
                have h4 : HasDerivAt (fun s => Real.exp (-c * s)) (Real.exp (-c * s) * (-c * 1)) s :=
                  ((hasDerivAt_id' s).const_mul (-c)).exp
                have h5 : HasDerivAt (fun s => Real.exp (-c * s) * v (φ s))
                    (Real.exp (-c * s) * (-c * 1) * v (φ s) + Real.exp (-c * s) * fderiv ℝ v (φ s) (D s)) s :=
                  h4.mul h3
                rw [h5.deriv]
                ring
              have hII := hW.intervalIntegrable_deriv.congr_ae (by
                filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mpr hderiv] with x hx
                exact hx)
              refine ⟨hII, ?_⟩
              rw [← intervalIntegral.integral_congr_ae hderiv, hW.integral_deriv_eq_sub]
              simp [hφ0]
            set g : ℝ → ℝ := fun s => Real.exp (-c * s) *
                  (M.r (φ s, f.1 (s, z)) + M.lam * ∫ y, v y ∂(M.Q (φ s, f.1 (s, z)))) with hg
            have hgII : ∀ T, 0 ≤ T → IntervalIntegrable g volume 0 T := fun T hT =>
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hgint.mono_set Set.Ioc_subset_Ioi_self)
            have hcomp : ∀ T, 0 ≤ T → ∫ s in (0:ℝ)..T, g s ≤ v z - Real.exp (-c * T) * v (φ T) := by
              intro T hT
              obtain ⟨hII, heq⟩ := hFTC T hT
              have h := intervalIntegral.integral_mono_on hT hII (hgII T hT).neg (fun s _ => by
                have := mul_le_mul_of_nonneg_left (hHJB s) (Real.exp_pos (-c * s)).le
                simp only [Pi.neg_apply, hg]
                linarith)
              rw [heq] at h
              simp only [Pi.neg_apply, intervalIntegral.integral_neg] at h
              linarith
            have hcompeq : (∀ s, 0 ≤ s → fderiv ℝ v (φ s)
                  (M.μ (φ s, f.1 (s, z))) +
                  M.lam * ∫ y, (v y - v (φ s)) ∂(M.Q (φ s, f.1 (s, z))) +
                  M.r (φ s, f.1 (s, z)) = M.β * v (φ s)) → ∀ T, 0 ≤ T →
                ∫ s in (0:ℝ)..T, g s = v z - Real.exp (-c * T) * v (φ T) := by
              intro hE T hT
              obtain ⟨hII, heq⟩ := hFTC T hT
              have h : ∫ s in (0:ℝ)..T, Real.exp (-c * s) * (fderiv ℝ v (φ s) (D s) - c * v (φ s)) =
                  ∫ s in (0:ℝ)..T, -g s := by
                refine intervalIntegral.integral_congr fun s hs => ?_
                rw [Set.uIcc_of_le hT] at hs
                simp only [hg, hHJBeq hE s hs.1]
                ring
              rw [heq, intervalIntegral.integral_neg] at h
              linarith
            have hseq : ∀ n : ℕ, ∃ T : ℝ, (n:ℝ) ≤ T ∧ Real.exp (-c * T) * b (φ T) ≤ 1 / ((n:ℝ) + 1) := by
              intro n
              by_contra hcon
              push Not at hcon
              have h1 : ∫⁻ x in Set.Ioi (n:ℝ), ENNReal.ofReal (1 / ((n:ℝ)+1)) ≤
                  ∫⁻ x in Set.Ioi (0:ℝ), ‖Real.exp (-c * x) * b (φ x)‖ₑ := by
                calc _ ≤ ∫⁻ x in Set.Ioi (n:ℝ), ‖Real.exp (-c * x) * b (φ x)‖ₑ := by
                      refine setLIntegral_mono' measurableSet_Ioi fun x hx => ?_
                      rw [Real.enorm_eq_ofReal_abs]
                      exact ENNReal.ofReal_le_ofReal ((hcon x (le_of_lt hx)).le.trans (le_abs_self _))
                  _ ≤ _ := lintegral_mono_set (Set.Ioi_subset_Ioi (Nat.cast_nonneg n))
              rw [setLIntegral_const, Real.volume_Ioi,
                ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at h1
              exact absurd (lt_of_le_of_lt h1 hB0int.2) (lt_irrefl _)
            choose Tn hTn hTnb using hseq
            have hTt : Tendsto Tn atTop atTop := tendsto_atTop_mono hTn tendsto_natCast_atTop_atTop
            have hTn0 : ∀ n, 0 ≤ Tn n := fun n => (Nat.cast_nonneg n).trans (hTn n)
            have hW0 : Tendsto (fun n => Real.exp (-c * Tn n) * v (φ (Tn n))) atTop (𝓝 0) := by
              have hlim : Tendsto (fun n : ℕ => cv * (1 / ((n:ℝ) + 1))) atTop (𝓝 0) := by
                simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul cv
              refine squeeze_zero_norm (fun n => ?_) hlim
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have h1 := hvbd (φ (Tn n))
              have h2 := hTnb n
              simp only at h1
              have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-c * Tn n)).le
              have h4 := mul_le_mul_of_nonneg_left h2 hcv
              nlinarith
            have hlimR : Tendsto (fun n => v z - Real.exp (-c * Tn n) * v (φ (Tn n))) atTop (𝓝 (v z)) := by
              simpa using hW0.const_sub (v z)
            have hlimL := intervalIntegral_tendsto_integral_Ioi 0 hgint hTt
            refine ⟨hgint, le_of_tendsto_of_tendsto' hlimL hlimR fun n => hcomp _ (hTn0 n), fun hE => ?_⟩
            refine tendsto_nhds_unique hlimL ?_
            exact hlimR.congr fun n => (hcompeq hE _ (hTn0 n)).symm
          have L_onestep : ∀ (M : Model E U) (b : E → ℝ) (hb : PDIsBounding M.toJumpModel b) (v : EuclideanSpace ℝ (Fin d) → ℝ) (hvb : (fun x : E => v x) ∈ IBb b) (f : DecisionRule E U) (p : ℝ × E),    Integrable (fun q : ℝ × E => Real.exp (-M.β * q.1) * v q.2 +
              ∫ s in Set.Ioo 0 (q.1 - p.1), Real.exp (-M.β * (p.1 + s)) *
                M.r (M.flow (f.control p.2).toRelaxed p.2 s, f.1 (s, p.2))) (M.step f p) ∧
            ∫ q, (Real.exp (-M.β * q.1) * v q.2 +
              ∫ s in Set.Ioo 0 (q.1 - p.1), Real.exp (-M.β * (p.1 + s)) *
                M.r (M.flow (f.control p.2).toRelaxed p.2 s, f.1 (s, p.2))) ∂(M.step f p) =
            Real.exp (-M.β * p.1) * ∫ s in Set.Ioi 0, Real.exp (-(M.lam + M.β) * s) *
                (M.r (M.flow (f.control p.2).toRelaxed p.2 s, f.1 (s, p.2)) +
                  M.lam * ∫ y, v y ∂(M.Q (M.flow (f.control p.2).toRelaxed p.2 s, f.1 (s, p.2)))) := by
            clear * - L_step
            intro M b hb v hvb f p
            obtain ⟨t, z⟩ := p
            simp only
            have hexpP : IsProbabilityMeasure (expMeasure M.lam) := isProbabilityMeasure_expMeasure M.lam_pos
            have hlam := M.lam_pos
            have hβ := M.β_nonneg
            obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφb⟩ := hb
            obtain ⟨hvm, C, hC0, hvC⟩ := hvb
            have hjm : Measurable fun s : ℝ => M.jumpPoint f ((t, z), s) :=
              (M.measurable_jumpPoint f).comp (measurable_const.prodMk measurable_id)
            let κ : Kernel ℝ E := M.Q.comap (fun s : ℝ => M.jumpPoint f ((t, z), s)) hjm
            have : IsMarkovKernel κ := by infer_instance
            have hκ : ∀ s, κ s = M.Q (M.flow (f.control z).toRelaxed z s, f.1 (s, z)) := fun s => rfl
            have hgm : Measurable fun x : ℝ × E => (t + x.1, x.2) :=
              (measurable_const.add measurable_fst).prodMk measurable_snd
            have hstep : M.step f (t, z) =
                ((expMeasure M.lam) ⊗ₘ κ).map (fun x : ℝ × E => (t + x.1, x.2)) := by
              refine Measure.ext_of_lintegral _ fun h hh => ?_
              rw [L_step M f (t, z) h hh, lintegral_map hh hgm,
                Measure.lintegral_compProd (f := fun x => h (t + x.1, x.2)) (hh.comp hgm)]
              rfl
            have hφb' := hφb z (f.control z).toRelaxed
            have hφc : Continuous fun s => M.flow (f.control z).toRelaxed z s := M.flow_continuous _ _
            obtain ⟨φ, hφe⟩ : ∃ φ : ℝ → E, ∀ s, M.flow (f.control z).toRelaxed z s = φ s := ⟨_, fun s => rfl⟩
            obtain ⟨a, hae⟩ : ∃ a : ℝ → U, ∀ s, f.1 (s, z) = a s := ⟨_, fun s => rfl⟩
            have hφm : Measurable φ := by
              have : φ = fun s => M.flow (f.control z).toRelaxed z s := funext fun s => (hφe s).symm
              rw [this]; exact hφc.measurable
            have ham : Measurable a := by
              have : a = fun s => f.1 (s, z) := funext fun s => (hae s).symm
              rw [this]; exact f.2.comp (measurable_id.prodMk measurable_const)
            simp only [hφe, hae] at hκ hφb' ⊢
            clear hφe hae hφc
            rw [hstep]
            have hpdfm : Measurable (exponentialPDF M.lam) := (measurable_exponentialPDFReal M.lam).ennreal_ofReal
            have hexpL : ∀ h : ℝ → ENNReal, Measurable h → ∫⁻ s, h s ∂(expMeasure M.lam) =
                ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (M.lam * Real.exp (-(M.lam * s))) * h s := by
              intro h hh
              rw [show expMeasure M.lam = volume.withDensity (exponentialPDF M.lam) from rfl,
                lintegral_withDensity_eq_lintegral_mul _ hpdfm hh,
                ← setLIntegral_eq_of_support_subset (s := Set.Ici 0), ← setLIntegral_congr Ioi_ae_eq_Ici]
              · refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
                simp [exponentialPDF_of_nonneg (le_of_lt hs)]
              · intro s hs
                by_contra hn
                simp only [Set.mem_Ici, not_le] at hn
                simp [exponentialPDF_of_neg hn] at hs
            have hexpB : ∀ g : ℝ → ℝ, ∫ s, g s ∂(expMeasure M.lam) =
                ∫ s in Set.Ioi 0, M.lam * Real.exp (-(M.lam * s)) * g s := by
              intro g
              rw [show expMeasure M.lam = volume.withDensity (exponentialPDF M.lam) from rfl,
                integral_withDensity_eq_integral_toReal_smul hpdfm
                  (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
                ← integral_Ici_eq_integral_Ioi, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ici 0)]
              · refine setIntegral_congr_fun measurableSet_Ici (fun s hs => ?_)
                simp only [Set.mem_Ici] at hs
                rw [exponentialPDF_of_nonneg hs, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
              · intro s hs
                simp only [Set.mem_Ici, not_le] at hs
                simp [exponentialPDF_of_neg hs]
            have hIoi : ∀ s : ℝ, 0 ≤ s → expMeasure M.lam (Set.Ioi s) = ENNReal.ofReal (Real.exp (-(M.lam * s))) := by
              intro s hs
              rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
                cdf_expMeasure_eq M.lam_pos, if_pos hs, ← ENNReal.ofReal_one,
                ← ENNReal.ofReal_sub _ (by simp only [sub_nonneg, Real.exp_le_one_iff, Left.neg_nonpos_iff]; positivity)]
              congr 1; ring
            have hexp : ∀ s, Real.exp (-(M.lam * s)) * Real.exp (-M.β * (t + s)) =
                Real.exp (-M.β * t) * Real.exp (-(M.lam + M.β) * s) := by
              intro s; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
            have hI : ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(M.lam + M.β) * s) * b (φ s)) < ⊤ := by
              by_contra hn
              rw [not_lt, top_le_iff] at hn
              rw [hn, ENNReal.mul_top (by simpa using hlam)] at hφb'
              exact absurd hφb' (by simp)
            have hfin : ∀ c : ℝ, 0 ≤ c →
                ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (c * (Real.exp (-(M.lam + M.β) * s) * b (φ s))) < ⊤ := by
              intro c hc
              simp_rw [ENNReal.ofReal_mul hc]
              rw [lintegral_const_mul _ (by fun_prop)]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI
            have hpos : ∀ s : ℝ, 0 ≤ M.lam * Real.exp (-(M.lam * s)) := fun s => by positivity
            obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, ∀ s, k s = Real.exp (-M.β * (t + s)) * M.r (φ s, a s) :=
              ⟨_, fun s => rfl⟩
            have hkm : Measurable k := by
              have : k = fun s => Real.exp (-M.β * (t + s)) * M.r (φ s, a s) := funext hk
              rw [this]
              exact (Real.measurable_exp.comp (measurable_const.mul (measurable_const.add measurable_id))).mul
                (M.r_measurable.comp (hφm.prodMk ham))
            obtain ⟨Fk, hFk⟩ : ∃ Fk : ℝ → ℝ → ℝ, ∀ T s, Fk T s = if 0 < s ∧ s < T then k s else 0 :=
              ⟨_, fun T s => rfl⟩
            have hFkm : Measurable (Function.uncurry Fk) := by
              have : Function.uncurry Fk = fun x : ℝ × ℝ => if 0 < x.2 ∧ x.2 < x.1 then k x.2 else 0 :=
                funext fun x => hFk x.1 x.2
              rw [this]
              exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
                (measurableSet_lt measurable_snd measurable_fst)) (hkm.comp measurable_snd) measurable_const
            have hKeq : ∀ T, ∫ s in Set.Ioo 0 T, k s = ∫ s, Fk T s := by
              intro T
              rw [← integral_indicator measurableSet_Ioo]
              congr 1; funext s
              simp only [Set.indicator, Set.mem_Ioo, hFk]
            have hKm : Measurable fun T => ∫ s, Fk T s :=
              (hFkm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
            have hFint : Integrable (Function.uncurry Fk) ((expMeasure M.lam).prod volume) := by
              refine ⟨hFkm.aestronglyMeasurable, ?_⟩
              rw [HasFiniteIntegral, lintegral_prod_symm _ hFkm.enorm.aemeasurable]
              have hin : ∀ s, ∫⁻ T, ‖Function.uncurry Fk (T, s)‖ₑ ∂(expMeasure M.lam) ≤
                  (Set.Ioi 0).indicator (fun s => ENNReal.ofReal ((Real.exp (-M.β * t) * cr) *
                    (Real.exp (-(M.lam + M.β) * s) * b (φ s)))) s := by
                intro s
                by_cases hs : 0 < s
                · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hs)]
                  have : (fun T => ‖Function.uncurry Fk (T, s)‖ₑ) = (Set.Ioi s).indicator (fun _ => ‖k s‖ₑ) := by
                    funext T
                    by_cases hT : s < T <;> simp [Function.uncurry, hFk, hs, hT]
                  rw [this, lintegral_indicator_const measurableSet_Ioi, hIoi s hs.le, Real.enorm_eq_ofReal_abs,
                    ← ENNReal.ofReal_mul (abs_nonneg _)]
                  apply ENNReal.ofReal_le_ofReal
                  rw [hk, abs_mul, abs_of_pos (Real.exp_pos _)]
                  calc Real.exp (-M.β * (t + s)) * |M.r (φ s, a s)| * Real.exp (-(M.lam * s))
                      ≤ Real.exp (-M.β * (t + s)) * (cr * b (φ s)) * Real.exp (-(M.lam * s)) := by
                        gcongr; exact hr _ _
                    _ = _ := by linear_combination (cr * b (φ s)) * hexp s
                · rw [Set.indicator_of_notMem (by simpa using hs)]
                  simp [Function.uncurry, hFk, hs]
              calc ∫⁻ s, ∫⁻ T, ‖Function.uncurry Fk (T, s)‖ₑ ∂(expMeasure M.lam)
                  ≤ ∫⁻ s, (Set.Ioi 0).indicator (fun s => ENNReal.ofReal ((Real.exp (-M.β * t) * cr) *
                    (Real.exp (-(M.lam + M.β) * s) * b (φ s)))) s := lintegral_mono hin
                _ = _ := lintegral_indicator measurableSet_Ioi _
                _ < ⊤ := hfin _ (by positivity)
            have hKint : Integrable (fun T => ∫ s, Fk T s) (expMeasure M.lam) := hFint.integral_prod_left
            have hinner : ∀ s, ∫ T, Fk T s ∂(expMeasure M.lam) =
                (Set.Ioi 0).indicator (fun s => Real.exp (-(M.lam * s)) * k s) s := by
              intro s
              by_cases hs : 0 < s
              · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hs)]
                have : (fun T => Fk T s) = (Set.Ioi s).indicator (fun _ => k s) := by
                  funext T
                  by_cases hT : s < T <;> simp [hFk, hs, hT]
                rw [this, integral_indicator_const _ measurableSet_Ioi, measureReal_def, hIoi s hs.le,
                  ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
              · rw [Set.indicator_of_notMem (by simpa using hs)]
                simp [hFk, hs]
            have hQint : IntegrableOn (fun s => Real.exp (-(M.lam * s)) * k s) (Set.Ioi 0) := by
              have := hFint.integral_prod_right
              simp only [Function.uncurry_apply_pair, hinner] at this
              exact (integrable_indicator_iff measurableSet_Ioi).1 this
            have hKval : ∫ T, (∫ s, Fk T s) ∂(expMeasure M.lam) =
                ∫ s in Set.Ioi 0, Real.exp (-(M.lam * s)) * k s := by
              rw [integral_integral_swap hFint]
              simp only [hinner]
              exact integral_indicator measurableSet_Ioi
            have hvb' : ∀ x u, ∫⁻ y, ‖v y‖ₑ ∂(M.Q (x, u)) ≤ ENNReal.ofReal (C * (cQ * b x)) := by
              intro x u
              calc ∫⁻ y, ‖v y‖ₑ ∂(M.Q (x, u)) ≤ ∫⁻ y, ENNReal.ofReal C * ENNReal.ofReal (b y) ∂(M.Q (x, u)) :=
                    lintegral_mono fun y => by
                      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hC0]
                      exact ENNReal.ofReal_le_ofReal (hvC y)
                _ = ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (b y) ∂(M.Q (x, u)) :=
                    lintegral_const_mul _ hbm.ennreal_ofReal
                _ ≤ ENNReal.ofReal C * ENNReal.ofReal (cQ * b x) := by gcongr; exact hQ x u
                _ = _ := (ENNReal.ofReal_mul hC0).symm
            have hvint : ∀ x u, Integrable (fun y : E => v y) (M.Q (x, u)) := fun x u =>
              ⟨hvm.aestronglyMeasurable, lt_of_le_of_lt (hvb' x u) ENNReal.ofReal_lt_top⟩
            have hVm : Measurable fun s => ∫ y, v y ∂(M.Q (φ s, a s)) := by
              have := (hvm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
              simpa only [hκ] using this
            have hVnorm : ∀ s, ‖∫ y, v y ∂(M.Q (φ s, a s))‖ₑ ≤ ENNReal.ofReal (C * (cQ * b (φ s))) :=
              fun s => (enorm_integral_le_lintegral_enorm _).trans (hvb' _ _)
            have hPint : IntegrableOn (fun s => M.lam * Real.exp (-(M.lam * s)) *
                (Real.exp (-M.β * (t + s)) * ∫ y, v y ∂(M.Q (φ s, a s)))) (Set.Ioi 0) := by
              refine ⟨by fun_prop, ?_⟩
              refine lt_of_le_of_lt (lintegral_mono fun s => ?_)
                (hfin (M.lam * Real.exp (-M.β * t) * C * cQ) (by positivity))
              calc ‖M.lam * Real.exp (-(M.lam * s)) *
                    (Real.exp (-M.β * (t + s)) * ∫ y, v y ∂(M.Q (φ s, a s)))‖ₑ
                  = ENNReal.ofReal (M.lam * Real.exp (-(M.lam * s))) *
                    (ENNReal.ofReal (Real.exp (-M.β * (t + s))) * ‖∫ y, v y ∂(M.Q (φ s, a s))‖ₑ) := by
                    rw [← Real.enorm_eq_ofReal (hpos s), ← Real.enorm_eq_ofReal (Real.exp_pos _).le]
                    simp only [enorm_mul]
                _ ≤ ENNReal.ofReal (M.lam * Real.exp (-(M.lam * s))) *
                    (ENNReal.ofReal (Real.exp (-M.β * (t + s))) * ENNReal.ofReal (C * (cQ * b (φ s)))) := by
                    gcongr; exact hVnorm s
                _ = ENNReal.ofReal (M.lam * Real.exp (-(M.lam * s)) *
                    (Real.exp (-M.β * (t + s)) * (C * (cQ * b (φ s))))) := by
                    rw [ENNReal.ofReal_mul (hpos s), ENNReal.ofReal_mul (Real.exp_pos _).le]
                _ = _ := by congr 1; linear_combination (M.lam * C * cQ * b (φ s)) * hexp s
            obtain ⟨A, hA⟩ : ∃ A : ℝ × E → ℝ, ∀ x, A x = Real.exp (-M.β * (t + x.1)) * v x.2 :=
              ⟨_, fun x => rfl⟩
            have hAm : Measurable A := by
              have : A = fun x => Real.exp (-M.β * (t + x.1)) * v x.2 := funext hA
              rw [this]
              exact (Real.measurable_exp.comp (measurable_const.mul (measurable_const.add measurable_fst))).mul
                (hvm.comp measurable_snd)
            have hAint : Integrable A ((expMeasure M.lam) ⊗ₘ κ) := by
              refine ⟨hAm.aestronglyMeasurable, ?_⟩
              rw [HasFiniteIntegral, Measure.lintegral_compProd hAm.enorm]
              calc ∫⁻ s, ∫⁻ y, ‖A (s, y)‖ₑ ∂(κ s) ∂(expMeasure M.lam)
                  ≤ ∫⁻ s, ENNReal.ofReal (Real.exp (-M.β * (t + s)) * (C * (cQ * b (φ s)))) ∂(expMeasure M.lam) := by
                    refine lintegral_mono fun s => ?_
                    simp only [hA, enorm_mul, hκ]
                    rw [lintegral_const_mul' _ _ enorm_ne_top, Real.enorm_eq_ofReal (Real.exp_pos _).le,
                      ENNReal.ofReal_mul (Real.exp_pos _).le]
                    gcongr; exact hvb' _ _
                _ = ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (M.lam * Real.exp (-(M.lam * s))) *
                    ENNReal.ofReal (Real.exp (-M.β * (t + s)) * (C * (cQ * b (φ s)))) :=
                    hexpL _ (by fun_prop)
                _ = ∫⁻ s in Set.Ioi 0, ENNReal.ofReal ((M.lam * Real.exp (-M.β * t) * C * cQ) *
                    (Real.exp (-(M.lam + M.β) * s) * b (φ s))) := by
                    refine lintegral_congr fun s => ?_
                    rw [← ENNReal.ofReal_mul (hpos s)]
                    congr 1; linear_combination (M.lam * C * cQ * b (φ s)) * hexp s
                _ < ⊤ := hfin _ (by positivity)
            simp only [← hk, hKeq]
            have hGm : Measurable (fun q : ℝ × E => Real.exp (-M.β * q.1) * v q.2 + ∫ s, Fk (q.1 - t) s) :=
              ((Real.measurable_exp.comp (measurable_fst.const_mul _)).mul (hvm.comp measurable_snd)).add
                (hKm.comp (measurable_fst.sub_const t))
            have hcomp : ∀ x : ℝ × E, Real.exp (-M.β * (t + x.1)) * v x.2 + ∫ s, Fk (t + x.1 - t) s =
                A x + ∫ s, Fk x.1 s := fun x => by rw [hA, add_sub_cancel_left]
            have hfst : (expMeasure M.lam ⊗ₘ κ).map Prod.fst = expMeasure M.lam := Measure.fst_compProd _ _
            have hK1 : Integrable (fun x : ℝ × E => ∫ s, Fk x.1 s) (expMeasure M.lam ⊗ₘ κ) := by
              have : Integrable (fun T => ∫ s, Fk T s) ((expMeasure M.lam ⊗ₘ κ).map Prod.fst) := by
                rw [hfst]; exact hKint
              exact this.comp_measurable measurable_fst
            have hK2 : ∫ x, (∫ s, Fk x.1 s) ∂(expMeasure M.lam ⊗ₘ κ) =
                ∫ T, (∫ s, Fk T s) ∂(expMeasure M.lam) := by
              calc _ = ∫ T, (∫ s, Fk T s) ∂((expMeasure M.lam ⊗ₘ κ).map Prod.fst) :=
                    (integral_map measurable_fst.aemeasurable hKm.aestronglyMeasurable).symm
                _ = _ := by rw [hfst]
            have hA2 : ∫ x, A x ∂(expMeasure M.lam ⊗ₘ κ) = ∫ s, Real.exp (-M.β * (t + s)) *
                ∫ y, v y ∂(M.Q (φ s, a s)) ∂(expMeasure M.lam) := by
              rw [Measure.integral_compProd hAint]
              simp only [hA, hκ, integral_const_mul]
            rw [integrable_map_measure hGm.aestronglyMeasurable hgm.aemeasurable,
              integral_map hgm.aemeasurable hGm.aestronglyMeasurable]
            simp only [Function.comp_def, hcomp]
            refine ⟨hAint.add hK1, ?_⟩
            rw [integral_add hAint hK1, hK2, hA2, hKval, hexpB, ← integral_add hPint hQint,
              ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
            simp only [hk]
            linear_combination (M.lam * ∫ y, v y ∂(M.Q (φ s, a s)) + M.r (φ s, a s)) * hexp s
          have L_bounds : ∀ (M : Model E U) (b : E → ℝ) (hb : PDIsBounding M.toJumpModel b) (hα : M.relaxedStage.alphaB b < 1),    (∀ (f : DecisionRule E U) (p : ℝ × E),
              ∫⁻ q, ENNReal.ofReal (Real.exp (-M.β * q.1) * b q.2) ∂(M.step f p) ≤
                M.relaxedStage.alphaB b * ENNReal.ofReal (Real.exp (-M.β * p.1) * b p.2)) ∧
            ∃ C : ENNReal, C < ⊤ ∧ ∀ (f : DecisionRule E U) (p : ℝ × E),
              ∫⁻ q, (∫⁻ s in Set.Ioo 0 (q.1 - p.1), ENNReal.ofReal (Real.exp (-M.β * (p.1 + s)) *
                b (M.flow (f.control p.2).toRelaxed p.2 s))) ∂(M.step f p) ≤
                C * ENNReal.ofReal (Real.exp (-M.β * p.1) * b p.2) := by
            clear * - L_step
            intro M b hb hα
            obtain ⟨hbm, hb0, cr, cQ, cφ, -, -, hcφ, -, -, hφ⟩ := hb
            have hl : 0 < M.lam := M.lam_pos
            have hexp : ∀ F : ℝ → ENNReal, Measurable F → ∫⁻ s, F s ∂(expMeasure M.lam) =
                ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (M.lam * Real.exp (-(M.lam * s))) * F s := by
              intro F hF
              have e1 : expMeasure M.lam = volume.withDensity (exponentialPDF M.lam) := rfl
              have e2 : Measurable (exponentialPDF M.lam) :=
                (measurable_exponentialPDFReal M.lam).ennreal_ofReal
              rw [e1, lintegral_withDensity_eq_lintegral_mul _ e2 hF,
                Measure.restrict_congr_set Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici]
              congr 1
              funext s
              by_cases hs : 0 ≤ s
              · simp only [Set.indicator_of_mem (Set.mem_Ici.2 hs), Pi.mul_apply]
                rw [exponentialPDF_of_nonneg hs]
              · have hs' : s ∉ Set.Ici (0:ℝ) := by simpa using hs
                rw [Set.indicator_of_notMem hs', Pi.mul_apply, exponentialPDF_of_neg (lt_of_not_ge hs),
                  zero_mul]
            have hexpI : ∀ u : ℝ, ∫⁻ s in Set.Ioi u, ENNReal.ofReal (M.lam * Real.exp (-(M.lam * s))) =
                ENNReal.ofReal (Real.exp (-(M.lam * u))) := by
              intro u
              have hi : IntegrableOn (fun s => M.lam * Real.exp (-(M.lam * s))) (Set.Ioi u) := by
                have := (integrableOn_exp_mul_Ioi (a := -M.lam) (by linarith) u).const_mul M.lam
                simp only [neg_mul] at this; exact this
              rw [← ofReal_integral_eq_lintegral_ofReal hi
                (Filter.Eventually.of_forall fun s => by positivity)]
              congr 1
              rw [integral_const_mul]
              have := integral_exp_mul_Ioi (a := -M.lam) (by linarith) u
              simp only [neg_mul] at this
              rw [this]
              field_simp
            have hK : Measurable fun s : ℝ => ENNReal.ofReal (M.lam * Real.exp (-(M.lam * s))) := by
              fun_prop
            refine ⟨fun f p => ?_, ?_⟩
            · obtain ⟨t, z⟩ := p
              simp only
              set α := (f.control z).toRelaxed with hαdef
              clear_value α
              have hfl : Measurable (M.flow α z) := (M.flow_continuous α z).measurable
              have hbQ : Measurable fun x : E × U => ∫⁻ z', ENNReal.ofReal (b z') ∂(M.Q x) :=
                hbm.ennreal_ofReal.lintegral_kernel
              set g : ℝ → ENNReal := fun s => ∫⁻ z', ENNReal.ofReal (b z') ∂(M.Q (M.jumpPoint f ((t, z), s)))
                with hgdef
              have hg : Measurable g :=
                hbQ.comp ((M.measurable_jumpPoint f).comp (measurable_const.prodMk measurable_id))
              have hmeas : Measurable fun q : ℝ × E => ENNReal.ofReal (Real.exp (-M.β * q.1) * b q.2) :=
                ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
                  (hbm.comp measurable_snd)).ennreal_ofReal
              have h1 : ∫⁻ q, ENNReal.ofReal (Real.exp (-M.β * q.1) * b q.2) ∂(M.step f (t, z)) =
                  ENNReal.ofReal (Real.exp (-M.β * t)) *
                    ∫⁻ s, ENNReal.ofReal (Real.exp (-M.β * s)) * g s ∂(expMeasure M.lam) := by
                rw [L_step M f (t, z) _ hmeas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                congr 1
                funext s
                simp only [hgdef]
                rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                congr 1
                funext z'
                rw [← ENNReal.ofReal_mul' (hb0 _), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
                  ← Real.exp_add]
                congr 3
                ring
              have h2 : ∫⁻ y, ENNReal.ofReal (b y) ∂(M.relaxedStage.kern z α) =
                  ENNReal.ofReal M.lam * ∫⁻ s in Set.Ioi 0,
                    ENNReal.ofReal (Real.exp (-(M.β + M.lam) * s)) * g s := by
                have : IsMarkovKernel α.1 := α.2
                have hmap : Measurable fun p : ℝ × U => (M.flow α z p.1, p.2) :=
                  (hfl.comp measurable_fst).prodMk measurable_snd
                have hd : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t)) := by
                  fun_prop
                simp only [JumpModel.relaxedStage]
                rw [lintegral_smul_measure, Measure.lintegral_bind M.Q.aemeasurable
                  hbm.ennreal_ofReal.aemeasurable]
                congr 1
                have hF2 : Measurable fun a : ℝ × U =>
                    ∫⁻ z', ENNReal.ofReal (b z') ∂(M.Q (M.flow α z a.1, a.2)) := hbQ.comp hmap
                rw [JumpModel.occupation, lintegral_map hbQ hmap, Measure.lintegral_compProd hF2,
                  lintegral_withDensity_eq_lintegral_mul _ hd hF2.lintegral_kernel_prod_right']
                congr 1
                funext s
                simp only [Pi.mul_apply]
                congr 1
                subst hαdef
                have hu : Measurable fun u : U => ∫⁻ z', ENNReal.ofReal (b z')
                    ∂(M.Q (M.flow (f.control z).toRelaxed z s, u)) :=
                  hbQ.comp measurable_prodMk_left
                show ∫⁻ u, _ ∂(Kernel.deterministic (f.control z).1 (f.control z).2 s) = _
                rw [Kernel.deterministic_apply, lintegral_dirac' _ hu]
                rfl
              have h3 : ∫⁻ s, ENNReal.ofReal (Real.exp (-M.β * s)) * g s ∂(expMeasure M.lam) =
                  ∫⁻ y, ENNReal.ofReal (b y) ∂(M.relaxedStage.kern z α) := by
                have hF : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-M.β * s)) * g s :=
                  (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal.mul hg
                rw [hexp (fun s : ℝ => ENNReal.ofReal (Real.exp (-M.β * s)) * g s) hF, h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                congr 1
                funext s
                rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul hl.le]
                congr 2
                rw [mul_assoc, ← Real.exp_add]
                ring_nf
              have h4 : ∫⁻ y, ENNReal.ofReal (b y) ∂(M.relaxedStage.kern z α) ≤
                  M.relaxedStage.alphaB b * ENNReal.ofReal (b z) := by
                have hq : (∫⁻ y, ENNReal.ofReal (b y) ∂(M.relaxedStage.kern z α)) / ENNReal.ofReal (b z) ≤
                    M.relaxedStage.alphaB b :=
                  le_iSup₂ (f := fun x a => (∫⁻ z', ENNReal.ofReal (b z') ∂(M.relaxedStage.kern x a)) /
                    ENNReal.ofReal (b x)) z α
                by_cases h0 : ENNReal.ofReal (b z) = 0
                · have hz : ∫⁻ y, ENNReal.ofReal (b y) ∂(M.relaxedStage.kern z α) = 0 := by
                    by_contra hne
                    rw [h0, ENNReal.div_zero hne] at hq
                    exact absurd (lt_of_le_of_lt hq hα) (by simp)
                  rw [hz]
                  exact bot_le
                · rwa [ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top] at hq
              rw [h1, h3, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm]
              gcongr
            · refine ⟨ENNReal.ofReal (cφ / M.lam), ENNReal.ofReal_lt_top, fun f p => ?_⟩
              obtain ⟨t, z⟩ := p
              simp only
              set α := (f.control z).toRelaxed with hαdef
              have hfl : Measurable (M.flow α z) := (M.flow_continuous α z).measurable
              set H : ℝ → ENNReal := fun u =>
                ENNReal.ofReal (Real.exp (-M.β * (t + u)) * b (M.flow α z u)) with hHdef
              have hH : Measurable H := by
                simp only [hHdef]
                exact ((Real.measurable_exp.comp (measurable_const.mul (measurable_const.add
                  measurable_id))).mul (hbm.comp hfl)).ennreal_ofReal
              have hmeasG : ∀ {X : Type} [MeasurableSpace X] (c : X → ℝ), Measurable c →
                  Measurable fun x => ∫⁻ u in Set.Ioo 0 (c x), H u := by
                intro X _ c hc
                have e : (fun x => ∫⁻ u in Set.Ioo 0 (c x), H u) = fun x => ∫⁻ u,
                    ({y : X × ℝ | 0 < y.2 ∧ y.2 < c y.1}.indicator (fun y => H y.2)) (x, u) := by
                  funext x
                  rw [← lintegral_indicator measurableSet_Ioo]
                  rfl
                rw [e]
                apply Measurable.lintegral_prod_right'
                exact (hH.comp measurable_snd).indicator
                  ((measurableSet_lt measurable_const measurable_snd).inter
                    (measurableSet_lt measurable_snd (hc.comp measurable_fst)))
              rw [L_step M f (t, z) (fun q => ∫⁻ u in Set.Ioo 0 (q.1 - t), H u)
                (hmeasG (fun q : ℝ × E => q.1 - t) (measurable_fst.sub_const t))]
              simp only [add_sub_cancel_left, lintegral_const, measure_univ, mul_one]
              rw [hexp (fun s => ∫⁻ u in Set.Ioo 0 s, H u) (hmeasG (fun s : ℝ => s) measurable_id)]
              set K : ℝ → ENNReal := fun s => ENNReal.ofReal (M.lam * Real.exp (-(M.lam * s))) with hKdef
              set S : Set (ℝ × ℝ) := {x | 0 < x.2 ∧ x.2 < x.1} with hSdef
              have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
                (measurableSet_lt measurable_snd measurable_fst)
              set G : ℝ → ℝ → ENNReal := fun s u => S.indicator (fun x => K x.1 * H x.2) (s, u) with hGdef
              have hGm : Measurable (Function.uncurry G) :=
                ((hK.comp measurable_fst).mul (hH.comp measurable_snd)).indicator hS
              have hL : ∫⁻ s in Set.Ioi 0, K s * ∫⁻ u in Set.Ioo 0 s, H u = ∫⁻ s, ∫⁻ u, G s u := by
                rw [← lintegral_indicator measurableSet_Ioi]
                congr 1
                funext s
                by_cases hs : 0 < s
                · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hs), ← lintegral_indicator measurableSet_Ioo,
                    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  congr 1
                  funext u
                  by_cases hu : u ∈ Set.Ioo 0 s
                  · rw [Set.indicator_of_mem hu, hGdef]
                    simp only
                    rw [Set.indicator_of_mem (show (s, u) ∈ S from hu)]
                  · rw [Set.indicator_of_notMem hu, hGdef, mul_zero]
                    simp only
                    rw [Set.indicator_of_notMem (show (s, u) ∉ S from hu)]
                · rw [Set.indicator_of_notMem (by simpa using hs)]
                  have : ∀ u, G s u = 0 := fun u =>
                    Set.indicator_of_notMem (fun h => hs (h.1.trans h.2)) _
                  simp only [this, lintegral_zero]
              have hR : ∫⁻ u, ∫⁻ s, G s u =
                  ∫⁻ u in Set.Ioi 0, H u * ENNReal.ofReal (Real.exp (-(M.lam * u))) := by
                rw [← lintegral_indicator measurableSet_Ioi]
                congr 1
                funext u
                by_cases hu : 0 < u
                · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hu), ← hexpI u,
                    ← lintegral_indicator measurableSet_Ioi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  congr 1
                  funext s
                  by_cases hs : s ∈ Set.Ioi u
                  · rw [Set.indicator_of_mem hs, hGdef]
                    simp only
                    rw [Set.indicator_of_mem (show (s, u) ∈ S from ⟨hu, hs⟩), mul_comm]
                  · rw [Set.indicator_of_notMem hs, hGdef, mul_zero]
                    simp only
                    rw [Set.indicator_of_notMem (show (s, u) ∉ S from fun h => hs h.2)]
                · rw [Set.indicator_of_notMem (by simpa using hu)]
                  have : ∀ s, G s u = 0 := fun s =>
                    Set.indicator_of_notMem (fun h => hu h.1) _
                  simp only [this, lintegral_zero]
              rw [hL, lintegral_lintegral_swap hGm.aemeasurable, hR]
              have hI : ∫⁻ u in Set.Ioi 0, H u * ENNReal.ofReal (Real.exp (-(M.lam * u))) =
                  ENNReal.ofReal (Real.exp (-M.β * t)) * ∫⁻ u in Set.Ioi (0 : ℝ),
                    ENNReal.ofReal (Real.exp (-(M.lam + M.β) * u) * b (M.flow α z u)) := by
                rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                congr 1
                funext u
                simp only [hHdef]
                rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hb0 _)),
                  ← ENNReal.ofReal_mul (Real.exp_pos _).le]
                congr 1
                have e : Real.exp (-M.β * (t + u)) * Real.exp (-(M.lam * u)) =
                    Real.exp (-M.β * t) * Real.exp (-(M.lam + M.β) * u) := by
                  rw [← Real.exp_add, ← Real.exp_add]; ring_nf
                linear_combination b (M.flow α z u) * e
              rw [hI]
              have h3 := hφ z α
              have h4 : ∫⁻ u in Set.Ioi (0 : ℝ),
                    ENNReal.ofReal (Real.exp (-(M.lam + M.β) * u) * b (M.flow α z u)) ≤
                  ENNReal.ofReal (cφ / M.lam * b z) := by
                have e : ENNReal.ofReal (cφ * b z) =
                    ENNReal.ofReal M.lam * ENNReal.ofReal (cφ / M.lam * b z) := by
                  rw [← ENNReal.ofReal_mul hl.le]
                  congr 1
                  field_simp
                rw [e] at h3
                exact (ENNReal.mul_le_mul_iff_right (by simpa using hl) ENNReal.ofReal_ne_top).1 h3
              calc ENNReal.ofReal (Real.exp (-M.β * t)) * ∫⁻ u in Set.Ioi (0 : ℝ),
                    ENNReal.ofReal (Real.exp (-(M.lam + M.β) * u) * b (M.flow α z u))
                  ≤ ENNReal.ofReal (Real.exp (-M.β * t)) * ENNReal.ofReal (cφ / M.lam * b z) :=
                    by gcongr
                _ = ENNReal.ofReal (cφ / M.lam) * ENNReal.ofReal (Real.exp (-M.β * t) * b z) := by
                    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
                      ← ENNReal.ofReal_mul (div_nonneg hcφ hl.le)]
                    congr 1
                    ring
          have L_meas : ∀ (M : Model E U) (b : E → ℝ) (hb : PDIsBounding M.toJumpModel b) (f : DecisionRule E U),    Measurable (fun pq : (ℝ × E) × (ℝ × E) =>
              ∫ s in Set.Ioo 0 (pq.2.1 - pq.1.1), Real.exp (-M.β * (pq.1.1 + s)) *
                M.r (M.flow (f.control pq.1.2).toRelaxed pq.1.2 s, f.1 (s, pq.1.2))) ∧
            Measurable (fun pq : (ℝ × E) × (ℝ × E) =>
              ∫⁻ s in Set.Ioo 0 (pq.2.1 - pq.1.1), ENNReal.ofReal (Real.exp (-M.β * (pq.1.1 + s)) *
                b (M.flow (f.control pq.1.2).toRelaxed pq.1.2 s))) := by
            clear * - 
            intro M b hb f
            classical
            have h1 := JumpModel.measurable_flow_rule M.toJumpModel f
            have h2 : Measurable (fun x : ((ℝ × E) × (ℝ × E)) × ℝ => (x.1.1.2, x.2)) := by fun_prop
            have h3 := h1.comp h2
            have hfl : Measurable (fun x : ((ℝ × E) × (ℝ × E)) × ℝ =>
                M.flow (f.control x.1.1.2).toRelaxed x.1.1.2 x.2) := h3
            have hexp : Measurable (fun x : ((ℝ × E) × (ℝ × E)) × ℝ => Real.exp (-M.β * (x.1.1.1 + x.2))) :=
              Real.measurable_exp.comp (measurable_const.mul
                ((measurable_fst.comp (measurable_fst.comp measurable_fst)).add measurable_snd))
            have hS : MeasurableSet {x : ((ℝ × E) × (ℝ × E)) × ℝ | x.2 ∈ Set.Ioo 0 (x.1.2.1 - x.1.1.1)} := by
              have h1 : Measurable (fun x : ((ℝ × E) × (ℝ × E)) × ℝ => x.1.2.1 - x.1.1.1) :=
                (measurable_fst.comp (measurable_snd.comp measurable_fst)).sub
                  (measurable_fst.comp (measurable_fst.comp measurable_fst))
              exact (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd h1)
            constructor
            · have hG : Measurable (fun x : ((ℝ × E) × (ℝ × E)) × ℝ =>
                  Set.indicator (Set.Ioo 0 (x.1.2.1 - x.1.1.1)) (fun s => Real.exp (-M.β * (x.1.1.1 + s)) *
                    M.r (M.flow (f.control x.1.1.2).toRelaxed x.1.1.2 s, f.1 (s, x.1.1.2))) x.2) := by
                have hg : Measurable (fun x : ((ℝ × E) × (ℝ × E)) × ℝ => Real.exp (-M.β * (x.1.1.1 + x.2)) *
                    M.r (M.flow (f.control x.1.1.2).toRelaxed x.1.1.2 x.2, f.1 (x.2, x.1.1.2))) :=
                  hexp.mul (M.r_measurable.comp (hfl.prodMk
                    (f.2.comp (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))))))
                simp only [Set.indicator]
                exact Measurable.ite hS hg measurable_const
              have := (hG.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
              convert this using 2 with pq
              exact (integral_indicator measurableSet_Ioo).symm
            · have hG : Measurable (fun x : ((ℝ × E) × (ℝ × E)) × ℝ =>
                  Set.indicator (Set.Ioo 0 (x.1.2.1 - x.1.1.1)) (fun s => ENNReal.ofReal
                    (Real.exp (-M.β * (x.1.1.1 + s)) *
                    b (M.flow (f.control x.1.1.2).toRelaxed x.1.1.2 s))) x.2) := by
                have hg : Measurable (fun x : ((ℝ × E) × (ℝ × E)) × ℝ => ENNReal.ofReal
                    (Real.exp (-M.β * (x.1.1.1 + x.2)) *
                    b (M.flow (f.control x.1.1.2).toRelaxed x.1.1.2 x.2))) :=
                  ENNReal.measurable_ofReal.comp (hexp.mul (hb.1.comp hfl))
                simp only [Set.indicator]
                exact Measurable.ite hS hg measurable_const
              have := hG.lintegral_prod_right' (ν := (volume : Measure ℝ))
              convert this using 2 with pq
              exact (lintegral_indicator measurableSet_Ioo _).symm
          have L_path : ∀ (M : Model E U) (b : E → ℝ) (hb : PDIsBounding M.toJumpModel b) (π : ℕ → DecisionRule E U) (ω : ℕ → ℝ × E) (h0 : (ω 0).1 = 0) (hmono : StrictMono (fun k => (ω k).1)) (htop : Tendsto (fun k => (ω k).1) atTop atTop),    AEStronglyMeasurable (fun t => Real.exp (-M.β * t) * M.r (M.X π ω t, M.control π ω t))
              (volume.restrict (Set.Ioi 0)) ∧
            (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-M.β * t) * b (M.X π ω t))) =
              ∑' k, ∫⁻ s in Set.Ioo 0 ((ω (k + 1)).1 - (ω k).1),
                ENNReal.ofReal (Real.exp (-M.β * ((ω k).1 + s)) *
                  b (M.flow ((π k).control (ω k).2).toRelaxed (ω k).2 s)) ∧
            (IntegrableOn (fun t => Real.exp (-M.β * t) * M.r (M.X π ω t, M.control π ω t)) (Set.Ioi 0) →
              HasSum (fun k => ∫ s in Set.Ioo 0 ((ω (k + 1)).1 - (ω k).1),
                Real.exp (-M.β * ((ω k).1 + s)) *
                  M.r (M.flow ((π k).control (ω k).2).toRelaxed (ω k).2 s, (π k).1 (s, (ω k).2)))
                (∫ t in Set.Ioi 0, Real.exp (-M.β * t) * M.r (M.X π ω t, M.control π ω t))) := by
            clear * - 
            intro M b hb π ω h0 hmono htop
            -- jump index on a sojourn interval
            have hJ : ∀ k t, (ω k).1 ≤ t → t < (ω (k + 1)).1 → jumpIndex ω t = k := by
              intro k t h1 h2
              unfold jumpIndex
              apply IsGreatest.csSup_eq
              refine ⟨h1, ?_⟩
              intro n hn
              by_contra hc
              have hc := lt_of_not_ge hc
              have : (ω (k + 1)).1 ≤ (ω n).1 := hmono.monotone (Nat.succ_le_of_lt hc)
              change (ω n).1 ≤ t at hn
              linarith
            have hX : ∀ k t, t ∈ Set.Ico (ω k).1 (ω (k + 1)).1 →
                M.X π ω t = M.flow ((π k).control (ω k).2).toRelaxed (ω k).2 (t - (ω k).1) ∧
                M.control π ω t = (π k).1 (t - (ω k).1, (ω k).2) := by
              intro k t ht
              have := hJ k t ht.1 ht.2
              simp only [JumpModel.X, JumpModel.control, this]
              exact ⟨trivial, trivial⟩
            -- union of the sojourn intervals
            have hU : (⋃ k : ℕ, Set.Ico (ω k).1 (ω (k + 1)).1) = Set.Ici 0 := by
              have := iUnion_Ico_map_succ_eq_Ici (f := fun k => (ω k).1)
                (fun a => hmono.monotone bot_le) (not_bddAbove_of_tendsto_atTop htop)
              simpa [Order.succ_eq_add_one, h0] using this
            have hD : Pairwise (Function.onFun Disjoint fun k : ℕ => Set.Ico (ω k).1 (ω (k + 1)).1) := by
              have := hmono.monotone.pairwise_disjoint_on_Ico_succ
              simpa [Order.succ_eq_add_one] using this
            have hMS : ∀ k : ℕ, MeasurableSet (Set.Ico (ω k).1 (ω (k + 1)).1) := fun k => measurableSet_Ico
            have hIoi : (volume.restrict (Set.Ioi (0:ℝ))) = volume.restrict (⋃ k : ℕ, Set.Ico (ω k).1 (ω (k + 1)).1) := by
              rw [hU]; exact Measure.restrict_congr_set Ioi_ae_eq_Ici
            -- translation
            have hpre : ∀ k : ℕ, (fun t : ℝ => t - (ω k).1) ⁻¹' Set.Ioo 0 ((ω (k + 1)).1 - (ω k).1) =
                Set.Ioo (ω k).1 (ω (k + 1)).1 := by
              intro k; ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
            have hmp : ∀ k : ℕ, MeasurePreserving (fun t : ℝ => t - (ω k).1) volume volume :=
              fun k => measurePreserving_sub_right volume _
            have hme : ∀ k : ℕ, MeasurableEmbedding (fun t : ℝ => t - (ω k).1) :=
              fun k => measurableEmbedding_subRight _
            have hgk : ∀ k : ℕ, Measurable (fun s : ℝ => Real.exp (-M.β * ((ω k).1 + s)) *
                M.r (M.flow ((π k).control (ω k).2).toRelaxed (ω k).2 s, (π k).1 (s, (ω k).2))) := by
              intro k
              exact (Real.measurable_exp.comp (measurable_const.mul (measurable_const.add measurable_id))).mul
                (M.r_measurable.comp (((M.flow_continuous _ _).measurable).prodMk
                  ((π k).2.comp (measurable_id.prodMk measurable_const))))
            have hEq : ∀ k : ℕ, ∀ t ∈ Set.Ico (ω k).1 (ω (k + 1)).1,
                Real.exp (-M.β * t) * M.r (M.X π ω t, M.control π ω t) =
                (fun s : ℝ => Real.exp (-M.β * ((ω k).1 + s)) *
                M.r (M.flow ((π k).control (ω k).2).toRelaxed (ω k).2 s, (π k).1 (s, (ω k).2))) (t - (ω k).1) := by
              intro k t ht
              obtain ⟨h1, h2⟩ := hX k t ht
              simp only [h1, h2, add_sub_cancel]
            have hEqb : ∀ k : ℕ, ∀ t ∈ Set.Ico (ω k).1 (ω (k + 1)).1,
                ENNReal.ofReal (Real.exp (-M.β * t) * b (M.X π ω t)) =
                (fun s : ℝ => ENNReal.ofReal (Real.exp (-M.β * ((ω k).1 + s)) *
                    b (M.flow ((π k).control (ω k).2).toRelaxed (ω k).2 s))) (t - (ω k).1) := by
              intro k t ht
              obtain ⟨h1, h2⟩ := hX k t ht
              simp only [h1, add_sub_cancel]
            refine ⟨?_, ?_, ?_⟩
            · rw [hIoi, aestronglyMeasurable_iUnion_iff]
              intro k
              refine ((hgk k).comp (measurable_sub_const (ω k).1)).aestronglyMeasurable.congr ?_
              filter_upwards [ae_restrict_mem (hMS k)] with t ht
              exact (hEq k t ht).symm
            · rw [hIoi, lintegral_iUnion hMS hD]
              congr 1; funext k
              rw [← setLIntegral_congr Ioo_ae_eq_Ico,
                setLIntegral_congr_fun measurableSet_Ioo (fun t ht => hEqb k t (Set.Ioo_subset_Ico_self ht)),
                ← hpre k]
              exact (hmp k).setLIntegral_comp_preimage_emb (hme k) (fun s : ℝ => ENNReal.ofReal
                (Real.exp (-M.β * ((ω k).1 + s)) * b (M.flow ((π k).control (ω k).2).toRelaxed (ω k).2 s))) _
            · intro hint
              rw [IntegrableOn, hIoi] at hint
              have := hasSum_integral_iUnion hMS hD hint
              rw [← hIoi] at this
              have key : ∀ k : ℕ, (∫ s in Set.Ioo 0 ((ω (k + 1)).1 - (ω k).1),
                  Real.exp (-M.β * ((ω k).1 + s)) *
                    M.r (M.flow ((π k).control (ω k).2).toRelaxed (ω k).2 s, (π k).1 (s, (ω k).2))) =
                  ∫ t in Set.Ico (ω k).1 (ω (k + 1)).1, Real.exp (-M.β * t) * M.r (M.X π ω t, M.control π ω t) := by
                intro k
                rw [← setIntegral_congr_set Ioo_ae_eq_Ico,
                  setIntegral_congr_fun measurableSet_Ioo (fun t ht => hEq k t (Set.Ioo_subset_Ico_self ht)),
                  ← hpre k]
                exact ((hmp k).setIntegral_preimage_emb (hme k) _ _).symm
              simp only [key]
              exact this
          have hb' := hb
          obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb'
          have hvb' := hvb
          obtain ⟨hvm, cv, hcv, hvbd⟩ := hvb'
          have hle : ∀ (x : E) (u : U), fderiv ℝ v x (M.μ (x, u)) +
              M.lam * ∫ y, (v y - v x) ∂(M.Q (x, u)) + M.r (x, u) ≤ M.β * v x := by
            intro x u
            have h1 := le_iSup (fun u : U => ((fderiv ℝ v x (M.μ (x, u)) +
                M.lam * ∫ y, (v y - v x) ∂(M.Q (x, u)) + M.r (x, u) : ℝ) : EReal)) u
            rw [hHJB x] at h1
            exact EReal.coe_le_coe_iff.1 h1
          have heqstar : ∀ x : E, fderiv ℝ v x (M.μ (x, fstar x)) +
              M.lam * ∫ y, (v y - v x) ∂(M.Q (x, fstar x)) + M.r (x, fstar x) = M.β * v x := by
            intro x
            refine le_antisymm (hle x _) ?_
            have h1 : (⨆ u : U, ((fderiv ℝ v x (M.μ (x, u)) +
                M.lam * ∫ y, (v y - v x) ∂(M.Q (x, u)) + M.r (x, u) : ℝ) : EReal)) ≤
                ((fderiv ℝ v x (M.μ (x, fstar x)) +
                M.lam * ∫ y, (v y - v x) ∂(M.Q (x, fstar x)) + M.r (x, fstar x) : ℝ) : EReal) :=
              iSup_le fun u => EReal.coe_le_coe_iff.2 (hfstar x u)
            rw [hHJB x] at h1
            exact EReal.coe_le_coe_iff.1 h1
          set fs : DecisionRule E U := ⟨fun p : ℝ × E => fstar (ψ p.2 p.1), hψ⟩ with hfs
          -- the deterministic value along a flow
          have hdetstar : ∀ z : E, (∫ s in Set.Ioi 0, Real.exp (-(M.lam + M.β) * s) *
                (M.r (M.flow (fs.control z).toRelaxed z s, fs.1 (s, z)) +
                  M.lam * ∫ y, v y ∂(M.Q (M.flow (fs.control z).toRelaxed z s, fs.1 (s, z))))) = v z := by
            intro z
            refine (L_det M b hb v O hO hEO hv hvb hle fs z).2.2 ?_
            intro s _
            have hfl : M.flow (fs.control z).toRelaxed z = ψ z := (M.flow_unique _ z (ψ z) (hψsol z)).symm
            rw [hfl]
            exact heqstar (ψ z s)
          let ρ : DecisionRule E U → ℝ × E → ℝ × E → ℝ := fun f p q =>
            ∫ s in Set.Ioo 0 (q.1 - p.1), Real.exp (-M.β * (p.1 + s)) *
              M.r (M.flow (f.control p.2).toRelaxed p.2 s, f.1 (s, p.2))
          let ρb : DecisionRule E U → ℝ × E → ℝ × E → ENNReal := fun f p q =>
            ∫⁻ s in Set.Ioo 0 (q.1 - p.1), ENNReal.ofReal (Real.exp (-M.β * (p.1 + s)) *
              b (M.flow (f.control p.2).toRelaxed p.2 s))
          let G : DecisionRule E U → E → ℝ := fun f z => ∫ s in Set.Ioi 0, Real.exp (-(M.lam + M.β) * s) *
                (M.r (M.flow (f.control z).toRelaxed z s, f.1 (s, z)) +
                  M.lam * ∫ y, v y ∂(M.Q (M.flow (f.control z).toRelaxed z s, f.1 (s, z))))
          have hρbound : ∀ f p q, ‖ρ f p q‖ₑ ≤ ENNReal.ofReal cr * ρb f p q := by
            intro f p q
            refine (enorm_integral_le_lintegral_enorm _).trans ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun s => ?_
            rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hcr]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have := hr (M.flow (f.control p.2).toRelaxed p.2 s) (f.1 (s, p.2))
            exact (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans_eq (mul_left_comm _ _ _)
          have hαlt : M.relaxedStage.alphaB b < ⊤ := lt_trans hα ENNReal.one_lt_top
          obtain ⟨hB1, C, hCtop, hB2⟩ := L_bounds M b hb hα
          have hgeom : ∀ y : ℝ, ∑' k : ℕ, C * (M.relaxedStage.alphaB b ^ k * ENNReal.ofReal y) ≠ ⊤ := by
            intro y
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
            refine ENNReal.mul_ne_top hCtop.ne (ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top)
            exact ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hα).ne'
          have key : ∀ (π : ℕ → DecisionRule E U) (x : E), ∃ (c a : ℕ → ℝ),
              M.Vpi π x = ((∑' k, c k : ℝ) : EReal) ∧ Summable c ∧ a 0 = v x ∧
              Tendsto a atTop (𝓝 0) ∧
              (∀ k, a (k + 1) + c k = ∫ ω, Real.exp (-M.β * (ω k).1) * G (π k) (ω k).2 ∂(M.law π x)) ∧
              (∀ k, a k = ∫ ω, Real.exp (-M.β * (ω k).1) * v (ω k).2 ∂(M.law π x)) ∧
              (∀ k, Integrable (fun ω => Real.exp (-M.β * (ω k).1) * G (π k) (ω k).2) (M.law π x)) ∧
              (∀ k, Integrable (fun ω => Real.exp (-M.β * (ω k).1) * v (ω k).2) (M.law π x)) := by
            intro π x
            obtain ⟨hP, h0⟩ := L_law0 M π x
            have hpair : ∀ k, Measurable (fun ω : ℕ → ℝ × E => (ω k, ω (k + 1))) := fun k =>
              (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
            have hlpair : ∀ k (H : (ℝ × E) × (ℝ × E) → ENNReal), Measurable H →
                ∫⁻ ω, H (ω k, ω (k + 1)) ∂(M.law π x) =
                  ∫⁻ ω, ∫⁻ q, H (ω k, q) ∂(M.step (π k) (ω k)) ∂(M.law π x) := by
              intro k H hH
              rw [← lintegral_map hH (hpair k), L_lawPair, Measure.lintegral_compProd hH,
                lintegral_map _ (measurable_pi_apply k)]
              exact hH.lintegral_kernel_prod_right'
            have hBk : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (-M.β * (ω k).1) * b (ω k).2) ∂(M.law π x) ≤
                M.relaxedStage.alphaB b ^ k * ENNReal.ofReal (b x) := by
              intro k
              induction k with
              | zero =>
                rw [lintegral_congr_ae (h0.mono fun ω hω => by rw [hω])]
                simp
              | succ k ih =>
                have hH : Measurable fun pq : (ℝ × E) × (ℝ × E) =>
                    ENNReal.ofReal (Real.exp (-M.β * pq.2.1) * b pq.2.2) := by
                  apply ENNReal.measurable_ofReal.comp
                  exact (Real.measurable_exp.comp (measurable_const.mul (measurable_fst.comp measurable_snd))).mul
                    (hbm.comp (measurable_snd.comp measurable_snd))
                have := hlpair k _ hH
                simp only at this
                rw [this]
                calc _ ≤ ∫⁻ ω, M.relaxedStage.alphaB b *
                      ENNReal.ofReal (Real.exp (-M.β * (ω k).1) * b (ω k).2) ∂(M.law π x) :=
                      lintegral_mono fun ω => hB1 (π k) (ω k)
                  _ = M.relaxedStage.alphaB b * ∫⁻ ω,
                      ENNReal.ofReal (Real.exp (-M.β * (ω k).1) * b (ω k).2) ∂(M.law π x) :=
                      lintegral_const_mul' _ _ hαlt.ne
                  _ ≤ M.relaxedStage.alphaB b * (M.relaxedStage.alphaB b ^ k * ENNReal.ofReal (b x)) :=
                      mul_le_mul' le_rfl ih
                  _ = _ := by rw [pow_succ', mul_assoc]
            have hDk : ∀ k, ∫⁻ ω, ρb (π k) (ω k) (ω (k + 1)) ∂(M.law π x) ≤
                C * (M.relaxedStage.alphaB b ^ k * ENNReal.ofReal (b x)) := by
              intro k
              rw [hlpair k (fun pq => ρb (π k) pq.1 pq.2) (L_meas M b hb (π k)).2]
              calc _ ≤ ∫⁻ ω, C * ENNReal.ofReal (Real.exp (-M.β * (ω k).1) * b (ω k).2) ∂(M.law π x) :=
                    lintegral_mono fun ω => hB2 (π k) (ω k)
                _ = C * ∫⁻ ω, ENNReal.ofReal (Real.exp (-M.β * (ω k).1) * b (ω k).2) ∂(M.law π x) :=
                    lintegral_const_mul' _ _ hCtop.ne
                _ ≤ _ := by exact mul_le_mul' le_rfl (hBk k)
            have hAmeas : ∀ k, Measurable (fun ω : ℕ → ℝ × E => Real.exp (-M.β * (ω k).1) * v (ω k).2) :=
              fun k => (Real.measurable_exp.comp (measurable_const.mul
                (measurable_fst.comp (measurable_pi_apply k)))).mul
                (hvm.comp (measurable_snd.comp (measurable_pi_apply k)))
            have hAnorm : ∀ k, ∫⁻ ω, ‖Real.exp (-M.β * (ω k).1) * v (ω k).2‖ₑ ∂(M.law π x) ≤
                ENNReal.ofReal cv * (M.relaxedStage.alphaB b ^ k * ENNReal.ofReal (b x)) := by
              intro k
              calc _ ≤ ∫⁻ ω, ENNReal.ofReal cv *
                    ENNReal.ofReal (Real.exp (-M.β * (ω k).1) * b (ω k).2) ∂(M.law π x) := by
                    refine lintegral_mono fun ω => ?_
                    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hcv]
                    refine ENNReal.ofReal_le_ofReal ?_
                    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                    have := hvbd (ω k).2
                    exact (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans_eq (mul_left_comm _ _ _)
                _ = ENNReal.ofReal cv * ∫⁻ ω,
                    ENNReal.ofReal (Real.exp (-M.β * (ω k).1) * b (ω k).2) ∂(M.law π x) :=
                    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
                _ ≤ ENNReal.ofReal cv * (M.relaxedStage.alphaB b ^ k * ENNReal.ofReal (b x)) :=
                    mul_le_mul' le_rfl (hBk k)
            have hAint : ∀ k, Integrable (fun ω => Real.exp (-M.β * (ω k).1) * v (ω k).2) (M.law π x) := by
              intro k
              refine ⟨(hAmeas k).aestronglyMeasurable, ?_⟩
              exact lt_of_le_of_lt (hAnorm k) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                    (ENNReal.mul_lt_top (ENNReal.pow_lt_top hαlt) ENNReal.ofReal_lt_top))
            have hρmeas : ∀ k, Measurable (fun ω : ℕ → ℝ × E => ρ (π k) (ω k) (ω (k + 1))) := by
              intro k
              have h := (L_meas M b hb (π k)).1
              exact h.comp (hpair k)
            have hρbmeas : ∀ k, Measurable (fun ω : ℕ → ℝ × E => ρb (π k) (ω k) (ω (k + 1))) := by
              intro k
              have h := (L_meas M b hb (π k)).2
              exact h.comp (hpair k)
            have hρnorm : ∀ k, ∫⁻ ω, ‖ρ (π k) (ω k) (ω (k + 1))‖ₑ ∂(M.law π x) ≤
                ENNReal.ofReal cr * (C * (M.relaxedStage.alphaB b ^ k * ENNReal.ofReal (b x))) := by
              intro k
              calc _ ≤ ∫⁻ ω, ENNReal.ofReal cr * ρb (π k) (ω k) (ω (k + 1)) ∂(M.law π x) :=
                    lintegral_mono fun ω => hρbound _ _ _
                _ = ENNReal.ofReal cr * ∫⁻ ω, ρb (π k) (ω k) (ω (k + 1)) ∂(M.law π x) :=
                    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
                _ ≤ _ := by exact mul_le_mul' le_rfl (hDk k)
            have hρsum : ∑' k, ∫⁻ ω, ‖ρ (π k) (ω k) (ω (k + 1))‖ₑ ∂(M.law π x) ≠ ⊤ := by
              refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hρnorm)
              rw [ENNReal.tsum_mul_left]
              exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hgeom (b x))
            have hρint : ∀ k, Integrable (fun ω => ρ (π k) (ω k) (ω (k + 1))) (M.law π x) := by
              intro k
              refine ⟨(hρmeas k).aestronglyMeasurable, ?_⟩
              unfold HasFiniteIntegral
              refine lt_of_le_of_lt (hρnorm k) ?_
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hCtop
                    (ENNReal.mul_lt_top (ENNReal.pow_lt_top hαlt) ENNReal.ofReal_lt_top))
            have hstepk : ∀ k, Integrable (fun ω => Real.exp (-M.β * (ω k).1) * G (π k) (ω k).2) (M.law π x) ∧
                (∫ ω, Real.exp (-M.β * (ω (k + 1)).1) * v (ω (k + 1)).2 ∂(M.law π x)) +
                  (∫ ω, ρ (π k) (ω k) (ω (k + 1)) ∂(M.law π x)) =
                  ∫ ω, Real.exp (-M.β * (ω k).1) * G (π k) (ω k).2 ∂(M.law π x) := by
              intro k
              have hHm : Measurable (fun pq : (ℝ × E) × (ℝ × E) =>
                  Real.exp (-M.β * pq.2.1) * v pq.2.2 + ρ (π k) pq.1 pq.2) :=
                ((Real.measurable_exp.comp (measurable_const.mul (measurable_fst.comp measurable_snd))).mul
                  (hvm.comp (measurable_snd.comp measurable_snd))).add (L_meas M b hb (π k)).1
              have hHint : Integrable (fun pq : (ℝ × E) × (ℝ × E) =>
                  Real.exp (-M.β * pq.2.1) * v pq.2.2 + ρ (π k) pq.1 pq.2)
                  (((M.law π x).map (fun ω => ω k)) ⊗ₘ (M.step (π k))) := by
                rw [← L_lawPair]
                exact (integrable_map_measure hHm.aestronglyMeasurable (hpair k).aemeasurable).2
                  ((hAint (k + 1)).add (hρint k))
              have hKm : StronglyMeasurable (fun p : ℝ × E => ∫ q, (Real.exp (-M.β * q.1) * v q.2 +
                  ρ (π k) p q) ∂(M.step (π k) p)) :=
                hHm.stronglyMeasurable.integral_kernel_prod_right'
              have hpt : ∀ p : ℝ × E, ∫ q, (Real.exp (-M.β * q.1) * v q.2 + ρ (π k) p q) ∂(M.step (π k) p) =
                  Real.exp (-M.β * p.1) * G (π k) p.2 := fun p => (L_onestep M b hb v hvb (π k) p).2
              constructor
              · have hI := ((Measure.integrable_compProd_iff hHm.aestronglyMeasurable).1 hHint).2
                have hI2 : Integrable (fun p : ℝ × E => ∫ q, (Real.exp (-M.β * q.1) * v q.2 +
                    ρ (π k) p q) ∂(M.step (π k) p)) ((M.law π x).map (fun ω => ω k)) :=
                  hI.mono' hKm.aestronglyMeasurable (ae_of_all _ fun p => norm_integral_le_integral_norm _)
                have hI3 := (integrable_map_measure hKm.aestronglyMeasurable
                  (measurable_pi_apply k).aemeasurable).1 hI2
                refine hI3.congr (ae_of_all _ fun ω => ?_)
                exact hpt (ω k)
              · rw [← integral_add (hAint (k + 1)) (hρint k)]
                have e1 : ∫ ω, (Real.exp (-M.β * (ω (k + 1)).1) * v (ω (k + 1)).2 +
                    ρ (π k) (ω k) (ω (k + 1))) ∂(M.law π x) =
                    ∫ pq, (Real.exp (-M.β * pq.2.1) * v pq.2.2 + ρ (π k) pq.1 pq.2)
                      ∂((M.law π x).map (fun ω => (ω k, ω (k + 1)))) :=
                  (integral_map (hpair k).aemeasurable hHm.aestronglyMeasurable).symm
                rw [e1, L_lawPair, Measure.integral_compProd hHint,
                  integral_map (measurable_pi_apply k).aemeasurable hKm.aestronglyMeasurable]
                exact integral_congr_ae (ae_of_all _ fun ω => hpt (ω k))
            refine ⟨fun k => ∫ ω, ρ (π k) (ω k) (ω (k + 1)) ∂(M.law π x),
              fun k => ∫ ω, Real.exp (-M.β * (ω k).1) * v (ω k).2 ∂(M.law π x), ?_, ?_, ?_, ?_, ?_,
              fun k => rfl, ?_, hAint⟩
            · have hfin : ∀ᵐ ω ∂(M.law π x), ∑' k, ρb (π k) (ω k) (ω (k + 1)) < ⊤ := by
                refine ae_lt_top (Measurable.ennreal_tsum hρbmeas) ?_
                rw [lintegral_tsum fun k => (hρbmeas k).aemeasurable]
                exact ne_top_of_le_ne_top (hgeom (b x)) (ENNReal.tsum_le_tsum hDk)
              have hgf := (L_good M π x).and hfin
              have hsumae : ∀ᵐ ω ∂(M.law π x), Summable fun k => ρ (π k) (ω k) (ω (k + 1)) := by
                refine hfin.mono fun ω hω => ?_
                refine Summable.of_norm ?_
                have h1 : ∑' k, ‖ρ (π k) (ω k) (ω (k + 1))‖ₑ ≠ ⊤ := by
                  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => hρbound _ _ _)
                  rw [ENNReal.tsum_mul_left]
                  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω.ne
                simpa using ENNReal.summable_toReal h1
              have hIint : Integrable (fun ω => ∑' k, ρ (π k) (ω k) (ω (k + 1))) (M.law π x) := by
                have hpsm : ∀ n, AEStronglyMeasurable (fun ω : ℕ → ℝ × E =>
                    ∑ k ∈ Finset.range n, ρ (π k) (ω k) (ω (k + 1))) (M.law π x) := fun n =>
                  (Finset.measurable_sum (Finset.range n) (fun k _ => hρmeas k)).aestronglyMeasurable
                have hlim : ∀ᵐ ω ∂(M.law π x), Tendsto (fun n => ∑ k ∈ Finset.range n,
                    ρ (π k) (ω k) (ω (k + 1))) atTop (𝓝 (∑' k, ρ (π k) (ω k) (ω (k + 1)))) :=
                  hsumae.mono fun ω hω => hω.hasSum.tendsto_sum_nat
                refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hpsm hlim, ?_⟩
                unfold HasFiniteIntegral
                calc _ ≤ ∫⁻ ω, ∑' k, ‖ρ (π k) (ω k) (ω (k + 1))‖ₑ ∂(M.law π x) :=
                      lintegral_mono fun ω => enorm_tsum_le_tsum_enorm
                  _ = ∑' k, ∫⁻ ω, ‖ρ (π k) (ω k) (ω (k + 1))‖ₑ ∂(M.law π x) :=
                      lintegral_tsum fun k => (hρmeas k).enorm.aemeasurable
                  _ < ⊤ := lt_top_iff_ne_top.2 hρsum
              have hinner : ∀ᵐ ω ∂(M.law π x),
                  MDPFinance.PDMDP.erealIntegral (volume.restrict (Set.Ioi (0 : ℝ))) (fun t =>
                    ((Real.exp (-M.β * t) * M.r (M.X π ω t, M.control π ω t) : ℝ) : EReal)) =
                  ((∑' k, ρ (π k) (ω k) (ω (k + 1)) : ℝ) : EReal) := by
                refine hgf.mono fun ω hω => ?_
                obtain ⟨⟨hω0, hmono, htop⟩, hω⟩ := hω
                have h0' : (ω 0).1 = 0 := by rw [hω0]
                obtain ⟨hae, hlin, hhs⟩ := L_path M b hb π ω h0' hmono htop
                have hIO : IntegrableOn (fun t => Real.exp (-M.β * t) * M.r (M.X π ω t, M.control π ω t))
                    (Set.Ioi 0) := by
                  refine ⟨hae, ?_⟩
                  unfold HasFiniteIntegral
                  calc _ ≤ ∫⁻ t in Set.Ioi 0, ENNReal.ofReal cr *
                        ENNReal.ofReal (Real.exp (-M.β * t) * b (M.X π ω t)) := by
                        refine lintegral_mono fun t => ?_
                        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hcr]
                        refine ENNReal.ofReal_le_ofReal ?_
                        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                        have := hr (M.X π ω t) (M.control π ω t)
                        exact (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans_eq (mul_left_comm _ _ _)
                    _ = ENNReal.ofReal cr * ∫⁻ t in Set.Ioi 0,
                        ENNReal.ofReal (Real.exp (-M.β * t) * b (M.X π ω t)) :=
                        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
                    _ < ⊤ := by
                        rw [hlin]
                        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω
                rw [L_ereal' _ _ hIO, (hhs hIO).tsum_eq]
              unfold JumpModel.Vpi
              have e2 : MDPFinance.PDMDP.erealIntegral (M.law π x) (fun ω =>
                  MDPFinance.PDMDP.erealIntegral (volume.restrict (Set.Ioi (0 : ℝ))) (fun t =>
                    ((Real.exp (-M.β * t) * M.r (M.X π ω t, M.control π ω t) : ℝ) : EReal))) =
                  MDPFinance.PDMDP.erealIntegral (M.law π x)
                    (fun ω => ((∑' k, ρ (π k) (ω k) (ω (k + 1)) : ℝ) : EReal)) := by
                have hcongr : ∀ (f g : (ℕ → ℝ × E) → EReal), f =ᵐ[M.law π x] g →
                    MDPFinance.PDMDP.erealIntegral (M.law π x) f =
                      MDPFinance.PDMDP.erealIntegral (M.law π x) g := by
                  intro f g h
                  unfold MDPFinance.PDMDP.erealIntegral
                  have h1 : ∫⁻ ω, (f ω ⊔ 0).toENNReal ∂(M.law π x) = ∫⁻ ω, (g ω ⊔ 0).toENNReal ∂(M.law π x) :=
                    lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
                  have h2 : ∫⁻ ω, ((-f ω) ⊔ 0).toENNReal ∂(M.law π x) =
                      ∫⁻ ω, ((-g ω) ⊔ 0).toENNReal ∂(M.law π x) :=
                    lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
                  rw [h1, h2]
                exact hcongr _ _ hinner
              rw [e2, L_ereal _ _ hIint, integral_tsum (fun k => (hρmeas k).aestronglyMeasurable) hρsum]
            · refine Summable.of_norm ?_
              have h1 : ∑' k, ‖∫ ω, ρ (π k) (ω k) (ω (k + 1)) ∂(M.law π x)‖ₑ ≠ ⊤ :=
                ne_top_of_le_ne_top hρsum (ENNReal.tsum_le_tsum fun k => enorm_integral_le_lintegral_enorm _)
              have := ENNReal.summable_toReal h1
              simpa using this
            · show ∫ ω, Real.exp (-M.β * (ω 0).1) * v (ω 0).2 ∂(M.law π x) = v x
              rw [integral_congr_ae (h0.mono fun ω hω => by rw [hω])]
              simp
            · -- a → 0
              have hAn : ∀ k, ‖∫ ω, Real.exp (-M.β * (ω k).1) * v (ω k).2 ∂(M.law π x)‖ₑ ≤
                  ENNReal.ofReal cv * (M.relaxedStage.alphaB b ^ k * ENNReal.ofReal (b x)) := fun k =>
                (enorm_integral_le_lintegral_enorm _).trans (hAnorm k)
              have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal cv *
                  (M.relaxedStage.alphaB b ^ k * ENNReal.ofReal (b x))) atTop (𝓝 0) := by
                have h1 := ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 hα
                have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr (ENNReal.ofReal_ne_top (r := b x)))
                have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr (ENNReal.ofReal_ne_top (r := cv)))
                simpa using h3
              have h4 : Tendsto (fun k : ℕ => ‖∫ ω, Real.exp (-M.β * (ω k).1) * v (ω k).2 ∂(M.law π x)‖ₑ)
                  atTop (𝓝 0) :=
                tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hAn
              rw [tendsto_zero_iff_norm_tendsto_zero]
              have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
              simpa [Function.comp_def, toReal_enorm'] using h5
            · intro k
              exact (hstepk k).2
            · intro k
              exact (hstepk k).1
          have hVle : ∀ π x, M.Vpi π x ≤ ((v x : ℝ) : EReal) := by
            intro π x
            obtain ⟨c, a, hV, hsum, ha0, hat, hst, ha, hi1, hi2⟩ := key π x
            have hck : ∀ k, a (k + 1) + c k ≤ a k := by
              intro k
              rw [hst k, ha k]
              refine integral_mono (hi1 k) (hi2 k) fun ω => ?_
              exact mul_le_mul_of_nonneg_left (L_det M b hb v O hO hEO hv hvb hle (π k) (ω k).2).2.1
                (Real.exp_pos _).le
            have hn : ∀ n, ∑ k ∈ Finset.range n, c k ≤ v x - a n := by
              intro n
              induction n with
              | zero => simp [ha0]
              | succ n ih => rw [Finset.sum_range_succ]; linarith only [ih, hck n]
            have : ∑' k, c k ≤ v x :=
              le_of_tendsto_of_tendsto' hsum.hasSum.tendsto_sum_nat
                (by simpa using (tendsto_const_nhds (x := v x)).sub hat) hn
            rw [hV]
            exact EReal.coe_le_coe_iff.2 this
          have hVeq : ∀ x, M.Vpi (fun _ => fs) x = ((v x : ℝ) : EReal) := by
            intro x
            obtain ⟨c, a, hV, hsum, ha0, hat, hst, ha, hi1, hi2⟩ := key (fun _ => fs) x
            have hck : ∀ k, a (k + 1) + c k = a k := by
              intro k
              rw [hst k, ha k]
              refine integral_congr_ae (ae_of_all _ fun ω => ?_)
              simp only
              rw [show G fs (ω k).2 = v (ω k).2 from hdetstar (ω k).2]
            have hn : ∀ n, ∑ k ∈ Finset.range n, c k = v x - a n := by
              intro n
              induction n with
              | zero => simp [ha0]
              | succ n ih => rw [Finset.sum_range_succ]; linarith only [ih, hck n]
            have : ∑' k, c k = v x :=
              tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat
                (by simpa [hn] using (tendsto_const_nhds (x := v x)).sub hat)
            rw [hV, this]
          have hfirst : ∀ x : E, ((v x : ℝ) : EReal) = M.Vinf x := by
            intro x
            refine le_antisymm ?_ (iSup_le fun π => hVle π x)
            rw [← hVeq x]
            exact le_iSup (fun π => M.Vpi π x) (fun _ => fs)
          exact ⟨hfirst, fun x => (hVeq x).trans (hfirst x)⟩
