-- Prove2me | solution 1 for Mata2024.Bridges.independentDisjointFamilies
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:42:56.837432+00:00
-- url     : https://prove2.me/submissions/f6aa4075-fc01-43c9-8bcf-ca8a3c8d5e57

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution {Ω I J K V : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace V]
    (P : Measure Ω) (X : I → Ω → V) (hX : ∀ i, Measurable (X i)) (hI : iIndepFun X P)
    (f : J → I) (g : K → I) (hfg : Disjoint (range f) (range g)) :
    IndepFun (fun ω j => X (f j) ω) (fun ω k => X (g k) ω) P := by
  let m (i : I) := MeasurableSpace.comap (X i) inferInstance
  have H := indep_iSup_of_disjoint (μ:=P) (m:=m) (fun i => (hX i).comap_le)
    (hI.iIndep) hfg
  rw [IndepFun_iff_Indep]
  rw [MeasurableSpace.comap_process_pi,MeasurableSpace.comap_process_pi]
  rw [Indep_iff] at H ⊢
  intro s t hs ht
  have hf : (⨆ j, m (f j)) ≤ ⨆ j ∈ range f, m j :=
    iSup_le (fun j => le_iSup_of_le (f j) (le_iSup_of_le (mem_range_self j) le_rfl))
  have hg : (⨆ k, m (g k)) ≤ ⨆ k ∈ range g, m k :=
    iSup_le (fun k => le_iSup_of_le (g k) (le_iSup_of_le (mem_range_self k) le_rfl))
  exact H s t (hf s hs) (hg t ht)
