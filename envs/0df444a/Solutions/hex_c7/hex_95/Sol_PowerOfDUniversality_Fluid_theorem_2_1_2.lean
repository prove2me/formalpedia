-- Prove2me | solution 2 for PowerOfDUniversality.Fluid.theorem_2_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:35:24.588169+00:00
-- url     : https://prove2.me/submissions/1e6367ca-d16c-48c2-acc6-cba52d83223d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_57.hex_23.Def_PowerOfDUniversality_Fluid_Model
import Definitions.hex_93.hex_bb.Def_PowerOfDUniversality_Fluid_FluidSpace
import Theorems.hex_ef.hex_f2.Thm_PowerOfDUniversality_Fluid_jsqd_tendsto_in_prob
import Theorems.hex_2d.hex_38.Thm_PowerOfDUniversality_Fluid_fluid_measurable_jsqd
import Theorems.hex_89.hex_8a.Thm_PowerOfDUniversality_Fluid_fluid_cadlag_ae
import Theorems.hex_1c.hex_e9.Thm_PowerOfDUniversality_Fluid_subseqFluidLimit_of_tendstoInProb

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Fluid.Thm21Top

open PowerOfDUniversality.Fluid

/-- `SubseqFluidLimit` transfers along a measurable map: laws are computed through the
pushforward measure. -/
lemma subseq_transfer {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] (P : Measure Ω)
    (Φ : Ω → Ω₀) (hΦ : Measurable Φ) (b : ℕ∞) (lam : ℝ) (qinf : ℕ → ℝ)
    (Z' : ℕ → Ω₀ → ℝ → ℕ → ℝ) (h : SubseqFluidLimit (P.map Φ) b lam qinf Z') :
    SubseqFluidLimit P b lam qinf (fun j ω t => Z' j (Φ ω) t) := by
  intro φ hφ
  obtain ⟨ψ, hψ, Ω', mΩ', P', q, hP', hq, hconv⟩ := h φ hφ
  refine ⟨ψ, hψ, Ω', mΩ', P', q, hP', hq, ?_⟩
  obtain ⟨Ω'', m'', P'', Y, Ylim, hP'', hY, hYlim, hcad, hae⟩ := hconv
  refine ⟨Ω'', m'', P'', Y, Ylim, hP'', ?_, hYlim, hcad, hae⟩
  filter_upwards [hY] with n hn
  refine hn.trans ?_
  have hf := hn.aemeasurable_snd
  exact ⟨hf, hf.comp_measurable hΦ, AEMeasurable.map_map_of_aemeasurable hf hΦ.aemeasurable⟩

/-- The joint path of all clocks and marks. -/
def joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {b : ℕ∞} {lamN : ℕ → ℝ}
    (sys : ∀ j, System P (j + 1) b (lamN j)) (ω : Ω) : ℕ → ℕ → ℕ → ℝ :=
  fun j k r => (sys j).ξ k r ω

lemma measurable_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {b : ℕ∞}
    {lamN : ℕ → ℝ} (sys : ∀ j, System P (j + 1) b (lamN j)) : Measurable (joint sys) := by
  refine measurable_pi_lambda _ (fun j => measurable_pi_lambda _
    (fun k => measurable_pi_lambda _ (fun r => (sys j).measurable_ξ k r)))

lemma measurable_coord (j k r : ℕ) : Measurable (fun w : ℕ → ℕ → ℕ → ℝ => w j k r) :=
  (measurable_pi_apply r).comp ((measurable_pi_apply k).comp (measurable_pi_apply j))

/-- The `j`-th system rebuilt on the canonical space `ℕ → ℕ → ℕ → ℝ` (a space in `Type`). -/
noncomputable def liftSys {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (b : ℕ∞) (lamN : ℕ → ℝ) (sys : ∀ j, System P (j + 1) b (lamN j))
    (Q0 : ℕ → ℕ →₀ ℕ) (hocc : ∀ j, IsOccupancy (j + 1) b (Q0 j)) (j : ℕ) :
    System (P.map (joint sys)) (j + 1) b (lamN j) :=
  haveI : IsProbabilityMeasure (P.map (joint sys)) :=
    Measure.isProbabilityMeasure_map (measurable_joint sys).aemeasurable
  { ξ := fun k r w => w j k r
    Q0 := fun _ => Q0 j
    measurable_ξ := fun k r => measurable_coord j k r
    iIndep_ξ := by
      refine (iIndepFun_iff_map_fun_eq_infinitePi_map
        (X := fun (p : ℕ × ℕ) (w : ℕ → ℕ → ℕ → ℝ) => w j p.1 p.2)
        (fun p => measurable_coord j p.1 p.2)).mpr ?_
      have h0 := (sys j).iIndep_ξ.map_fun_eq_infinitePi_map
        (fun (p : ℕ × ℕ) => (sys j).measurable_ξ p.1 p.2)
      have hG : Measurable (fun (w : ℕ → ℕ → ℕ → ℝ) (p : ℕ × ℕ) => w j p.1 p.2) :=
        measurable_pi_lambda _ (fun p => measurable_coord j p.1 p.2)
      rw [Measure.map_map hG (measurable_joint sys)]
      have hm : ∀ p : ℕ × ℕ, (P.map (joint sys)).map (fun w => w j p.1 p.2) =
          P.map ((sys j).ξ p.1 p.2) := fun p => by
        rw [Measure.map_map (measurable_coord j p.1 p.2) (measurable_joint sys)]
        rfl
      simp_rw [hm]
      exact h0
    law_clock := fun k => by
      rw [Measure.map_map (measurable_coord j k 0) (measurable_joint sys)]
      exact (sys j).law_clock k
    law_mark := fun k r hr => by
      rw [Measure.map_map (measurable_coord j k r) (measurable_joint sys)]
      exact (sys j).law_mark k r hr
    measurable_Q0 := fun _ => measurable_const
    isOccupancy_Q0 := fun _ => hocc j
    indep_Q0 := indepFun_const_left _ _ }

lemma liftSys_fluid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (b : ℕ∞) (lamN : ℕ → ℝ) (sys : ∀ j, System P (j + 1) b (lamN j))
    (Q0 : ℕ → ℕ →₀ ℕ) (hocc : ∀ j, IsOccupancy (j + 1) b (Q0 j))
    (hsys : ∀ j ω, (sys j).Q0 ω = Q0 j) (pol : ℕ → Scheme) (j : ℕ) (ω : Ω) (t : ℝ) :
    (liftSys P b lamN sys Q0 hocc j).fluid (pol j) (joint sys ω) t = (sys j).fluid (pol j) ω t := by
  unfold System.fluid System.occ System.stateSeq System.count System.marks
  rw [hsys]
  rfl

end PowerOfDUniversality.Fluid.Thm21Top

open PowerOfDUniversality.Fluid PowerOfDUniversality.Fluid.Thm21Top

theorem solution (b : ℕ∞) (hb : 1 ≤ b) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (lamN : ℕ → ℝ) (hlamN : ∀ j, 0 ≤ lamN j)
    (hlim : Tendsto (fun j => lamN j / ((j : ℝ) + 1)) atTop (𝓝 lam))
    (d : ℕ → ℕ) (hd : ∀ j, 1 ≤ d j ∧ d j ≤ j + 1) (hdinf : Tendsto d atTop atTop)
    (qinf : ℕ → ℝ) (hqinf : qinf ∈ FluidSpace b) (Q0 : ℕ → ℕ →₀ ℕ)
    (hQ0 : Tendsto (fun j => l1dist (scaledOcc (j + 1) (Q0 j)) qinf) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : ∀ j, System P (j + 1) b (lamN j)) (hsys : ∀ j ω, (sys j).Q0 ω = Q0 j) :
    SubseqFluidLimit P b lam qinf (fun j ω t => (sys j).fluid (jsqd (j + 1) (d j)) ω t) := by
  obtain ⟨ω0⟩ := nonempty_of_isProbabilityMeasure P
  have hocc : ∀ j, IsOccupancy (j + 1) b (Q0 j) := fun j => hsys j ω0 ▸ (sys j).isOccupancy_Q0 ω0
  haveI : IsProbabilityMeasure (P.map (joint sys)) :=
    Measure.isProbabilityMeasure_map (measurable_joint sys).aemeasurable
  set P₀ := P.map (joint sys)
  set sys₀ := liftSys P b lamN sys Q0 hocc
  obtain ⟨q, hq, hconv⟩ := jsqd_tendsto_in_prob b hb lam hlam0 hlam1 lamN hlamN hlim d hd hdinf
    qinf hqinf Q0 hQ0 P₀ sys₀ (fun j ω => rfl)
  have h : SubseqFluidLimit P₀ b lam qinf
      (fun j ω t => (sys₀ j).fluid (jsqd (j + 1) (d j)) ω t) :=
    subseqFluidLimit_of_tendstoInProb P₀ b lam qinf _ q hq
      (fun j => (fluid_measurable_jsqd (sys₀ j) (d j)).aemeasurable)
      (fun j => fluid_cadlag_ae (Nat.succ_pos j) (hlamN j) (sys₀ j) _)
      hconv
  have htr := subseq_transfer P (joint sys) (measurable_joint sys) b lam qinf _ h
  convert htr using 1
  funext j ω t
  exact (liftSys_fluid P b lamN sys Q0 hocc hsys (fun j => jsqd (j + 1) (d j)) j ω t).symm
