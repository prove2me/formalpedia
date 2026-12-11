-- Prove2me | solution 1 for Mata2024.Bridges.switchRestartDriverLaws
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:47:01.688471+00:00
-- url     : https://prove2.me/submissions/04e5b9e7-0f61-48b1-8d62-a7d934bd4541

import Theorems.hex_d9.hex_34.Thm_Mata2024_Bridges_independentDisjointFamilies
import Theorems.hex_f2.hex_43.Thm_Mata2024_Bridges_independentFamilyLaw
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j : E) :
    let H := S.driver (0,i)
    let D (ω : Ω) (a : ℕ×E) := S.driver (a.1+1,a.2) ω
    IndepFun H D (S.Pmap i) ∧
      (S.Pmap i).map H = (S.Psingle i).map (fun ω t => (S.single i).X t ω) ∧
      (S.Pmap i).map D = (S.Pmap j).map (fun ω a => S.driver a ω) := by
  dsimp only
  have H := hS
  obtain ⟨_,_,_,_,hD,_,_,_,_,hDL,_,hInd,_⟩ := H
  let f (_ : Unit) : ℕ×E := (0,i)
  let g (a : ℕ×E) : ℕ×E := (a.1+1,a.2)
  have hg : Function.Injective g := by
    intro a b h
    exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h)) (by simpa only [g] using congrArg (fun z : ℕ×E => z.2) h)
  have hfg : Disjoint (range f) (range g) := by
    refine Set.disjoint_left.mpr ?_
    rintro a ⟨⟨⟩,rfl⟩ ⟨k,hk⟩
    exact Nat.succ_ne_zero _ (congrArg Prod.fst hk)
  have hM (a : ℕ×E) : Measurable (S.driver a) := hD a.1 a.2
  have h := Mata2024.Bridges.independentDisjointFamilies (S.Pmap i) S.driver hM (hInd i).1 f g hfg
  have h' := h.comp (measurable_pi_apply ()) measurable_id
  refine ⟨h',hDL i 0 i,?_⟩
  apply Mata2024.Bridges.independentFamilyLaw (S.Pmap i) (S.Pmap j)
    (fun a => S.driver (g a)) S.driver (fun a => hM (g a)) hM ((hInd i).1.precomp hg) (hInd j).1
  intro a
  exact (hDL i (a.1+1) a.2).trans (hDL j a.1 a.2).symm
