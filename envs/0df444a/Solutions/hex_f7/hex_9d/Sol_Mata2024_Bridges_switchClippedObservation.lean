-- Prove2me | solution 1 for Mata2024.Bridges.switchClippedObservation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:01:17.90166+00:00
-- url     : https://prove2.me/submissions/deac3a3a-86b6-42dd-9bd6-a8ed39c2c23d

import Theorems.hex_4b.hex_56.Thm_Mata2024_Bridges_adaptedClippedRawEvaluation
import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Theorems.hex_00.hex_d7.Thm_Mata2024_Bridges_switchCadlag
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (u : ℝ≥0) :
    ∃ G : ℝ≥0×Ω→ℝ×E,
      Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod (S.Fmap i u)] G ∧
      ∀ᵐ ω ∂S.Pmap i, ∀ t, G (t,ω) = (S.X (min u t) ω,S.H (min u t) ω) := by
  let e := Fintype.equivFin E
  let N := Fintype.card E
  let enc (j : E) := ((e j).val:ℝ)
  let dec (a : ℝ) := if h : ⌊a⌋₊ < N then e.symm ⟨⌊a⌋₊,h⟩ else i
  have hdec : Measurable dec :=
    (show Measurable (fun n : ℕ => if h : n < N then e.symm ⟨n,h⟩ else i) from
      measurable_of_countable _).comp Nat.measurable_floor
  have he (j : E) : dec (enc j) = j := by
    have H : ⌊enc j⌋₊ = (e j).val := Nat.floor_natCast _
    simp only [dec,H,dif_pos (show (e j).val < N from (e j).isLt)]
    exact e.symm_apply_apply j
  have hmenc : Measurable enc := fun s _ => hS.2.1 _
  have H := hS
  obtain ⟨_,_,_,_,_,_,hPath,_,_,_,_,_,hF⟩ := H
  let Z (t : ℝ≥0) (ω : Ω) := enc (S.H t ω)
  have hZ : Adapted (S.Fmap i) Z := fun t => hmenc.comp ((hF i).2.1 t)
  have hC : ∀ᵐ ω ∂S.Pmap i, ∀ t, ContinuousWithinAt (fun s => Z s ω) (Ici t) t := by
    filter_upwards [hPath i,Mata2024.Bridges.switchEpochBracket S hS i] with ω hp hB
    intro t
    let n := segmentIndex S t ω
    have hn := (hB.2.2.2.2 t n).mp rfl
    have h : (fun s => Z s ω) =ᶠ[𝓝[Ici t] t] (fun _ => Z t ω) := by
      have hI : ∀ᶠ s in 𝓝[Ici t] t, s < epoch S (n+1) ω :=
        (eventually_lt_nhds hn.2).filter_mono nhdsWithin_le_nhds
      filter_upwards [hI,self_mem_nhdsWithin] with s hs hst
      have hs' := (hB.2.2.2.2 s n).mpr ⟨hn.1.trans hst,hs⟩
      change enc (S.H s ω) = enc (S.H t ω)
      rw [(hp.2.2.2 s).1,(hp.2.2.2 t).1,hs']
    exact continuousWithinAt_const.congr_of_eventuallyEq h rfl
  obtain ⟨GX,hmGX,hGX⟩ := Mata2024.Bridges.adaptedClippedRawEvaluation (S.Pmap i) (S.Fmap i)
    S.X (hF i).1 ((Mata2024.Bridges.switchCadlag S hS i).mono (fun _ hw t => (hw t).1)) u
  obtain ⟨GH,hmGH,hGH⟩ := Mata2024.Bridges.adaptedClippedRawEvaluation (S.Pmap i) (S.Fmap i) Z hZ hC u
  refine ⟨fun a => (GX a,dec (GH a)),hmGX.prodMk (hdec.comp hmGH),?_⟩
  filter_upwards [hGX,hGH] with ω hx hh
  intro t
  rw [hx t,hh t]
  exact congrArg (Prod.mk _) (he _)
