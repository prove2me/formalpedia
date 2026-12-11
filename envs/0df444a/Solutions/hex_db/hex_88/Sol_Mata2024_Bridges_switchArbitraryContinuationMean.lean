-- Prove2me | solution 1 for Mata2024.Bridges.switchArbitraryContinuationMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:13.943272+00:00
-- url     : https://prove2.me/submissions/d704475e-4342-4f1a-90c8-98a8158e41aa

import Theorems.hex_b9.hex_a9.Thm_Mata2024_Bridges_singlePolicyContinuationMean
import Theorems.hex_aa.hex_23.Thm_Mata2024_Bridges_discountedSinglePolicyContinuationIntegrable
import Theorems.hex_d0.hex_19.Thm_Mata2024_Bridges_exponentialProductIntegrableConverse
import Theorems.hex_3f.hex_d7.Thm_Mata2024_Bridges_switchOptimalAffineLipschitz
import Theorems.hex_38.hex_88.Thm_Mata2024_Bridges_rawPathEvaluation
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i j : E) (hij : i ≠ j) (x : ℝ)
    (B R : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hmB : Measurable B) (hmR : Measurable R)
    (ρ : Policy Ω) (hρ : Admissible (S.single i) (S.q i+exitRate S i) x ρ)
    (hR : ∀ᵐ ω ∂S.Psingle i, ∀ t, R (t,fun s => (S.single i).X s ω) = ρ.R t ω)
    (hB : ∀ᵐ ω ∂S.Psingle i, ∀ T > (0:ℝ≥0),
       B (T,fun t => (S.single i).X t ω) =
         x+(S.single i).X T ω-leftLim (fun s : ℝ => ρ.L s.toNNReal ω) (T:ℝ)+
         leftLim (fun s : ℝ => ρ.R s.toNNReal ω) (T:ℝ)) :
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let p := S.rate i j / exitRate S i
    let μ := (ENNReal.ofReal p • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let w (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := Real.exp (-S.q i*(a.1:ℝ)) *
      affineExtend β (V S β) (B (a.1,a.2.1)+a.2.2) j
    let H (u : ℝ) := ∫ z,affineExtend β (V S β) (u+z) j ∂S.jumpLaw i j
    let U (t : ℝ) (ω : Ω) := Real.exp (-(S.q i+exitRate S i)*t) *
      H (reserve (S.single i) x ρ t.toNNReal ω)
    Integrable w μ ∧ (∫ a,w a ∂μ) = p*exitRate S i *
      fullOccupation (S.single i) (S.q i+exitRate S i) x ρ H ∧
    (∀ᵐ ω ∂S.Psingle i, IntegrableOn (fun t => U t ω) (Ici (0:ℝ))) ∧
      Integrable (fun ω => ∫ t in Ici (0:ℝ),U t ω) (S.Psingle i) ∧
    ∃ G : Ω×ℝ→ℝ, Measurable G ∧ Integrable G ((S.Psingle i).prod (volume.restrict (Ici (0:ℝ)))) ∧
      ∀ᵐ ω ∂S.Psingle i, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), G (ω,t) = U t ω := by
  dsimp only
  let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
  let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
  let p := S.rate i j / exitRate S i
  let J := S.jumpLaw i j
  let g (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := affineExtend β (V S β) (B (a.1,a.2.1)+a.2.2) j
  let ν := Tlaw.prod (Dlaw.prod J)
  letI : IsProbabilityMeasure (S.Psingle i) := (hS.1.2.2.1 i).1
  letI : IsProbabilityMeasure J := ((hS.1.2.2.1 i).2.2.2.2 j hij).2
  have hr : 0 < exitRate S i := (hS.1.2.2.1 i).2.2.2.1
  have hq : 0 < S.q i := (hS.1.2.2.1 i).2.2.1
  have hp : 0 ≤ p := div_nonneg (((hS.1.2.2.1 i).2.2.2.2 j hij).1) hr.le
  let v (z : ℝ) := affineExtend β (V S β) z j
  obtain ⟨hLip,hv⟩ := Mata2024.Bridges.switchOptimalAffineLipschitz S hS β hβ j
  have hmV : Measurable v := hLip.continuous.measurable
  have hmG : Measurable g := hmV.comp ((hmB.comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).add (measurable_snd.comp measurable_snd))
  let paths (ω : Ω) (t : ℝ≥0) := (S.single i).X t ω
  have hmy : Measurable paths := measurable_pi_lambda _ (fun t =>
    ((S.single i).adapted t).mono ((S.Fsingle i).le t) le_rfl)
  letI : IsProbabilityMeasure Dlaw := Measure.isProbabilityMeasure_map hmy.aemeasurable
  obtain ⟨W,hmW,hW⟩ := Mata2024.Bridges.rawPathEvaluation
  let C (z : Ω×ℝ≥0) := (z.2,paths z.1)
  have hmC : Measurable C := measurable_snd.prodMk (hmy.comp measurable_fst)
  have hX : ∀ᵐ ω ∂S.Psingle i, ∀ t, W (C (ω,t)) = (S.single i).X t ω := by
    filter_upwards [(S.single i).levy.cadlag_ae] with ω ho
    exact hW _ (fun t => (ho t).1)
  have HI := Mata2024.Bridges.discountedSinglePolicyContinuationIntegrable
    (S.Psingle i) (S.Fsingle i) (S.single i) (hS.2.1 i).1.1 ρ x (S.q i+exitRate S i)
    (add_pos hq hr) hρ J (hS.2.2 i j hij) v hmV |V S β 0 j| β (abs_nonneg _) (by linarith)
    hv B hmB hB (W ∘ C) (hmW.comp hmC) hX (R ∘ C) (hmR.comp hmC) hR
  have hInt : Integrable (fun a => Real.exp (-S.q i*(a.1:ℝ))*g a) ν :=
    Mata2024.Bridges.exponentialProductIntegrableConverse (Dlaw.prod J) (S.q i) (exitRate S i) hr g hmG HI
  have H := Mata2024.Bridges.singlePolicyContinuationMean (S.Psingle i) (S.Fsingle i) (S.single i)
    ρ x (S.q i) (exitRate S i) hr J v hmV B hmB hB
    (hρ.1.2.2.mono (fun _ ho =>
        ⟨⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩,⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2⟩⟩)) hInt
  rw [Measure.prod_smul_left]
  refine ⟨hInt.smul_measure ENNReal.ofReal_ne_top,?_,H.2⟩
  rw [integral_smul_measure,ENNReal.toReal_ofReal hp]
  change p*(∫ a,Real.exp (-S.q i*(a.1:ℝ))*g a ∂ν) = _
  rw [H.1]
  ring
