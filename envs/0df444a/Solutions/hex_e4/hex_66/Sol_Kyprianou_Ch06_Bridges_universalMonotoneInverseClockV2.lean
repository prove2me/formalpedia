-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.universalMonotoneInverseClockV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:42:04.957964+00:00
-- url     : https://prove2.me/submissions/2033c969-dd47-42c8-9178-008d026fff92

import Mathlib
import Theorems.hex_bd.hex_48.Thm_Kyprianou_Ch06_Bridges_inverseClockDenseTimeRepresentationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The two inverses of a monotone clock are universally measurable functions
of its coordinate path and level. -/
theorem solution :
    ∃ R A : (NNReal → NNReal) × NNReal → WithTop NNReal,
      Measurable R ∧ Measurable A ∧
      ∀ (l : NNReal → NNReal), Monotone l → ∀ s : NNReal,
        R (l,s) = excursionInverseClockV2 (fun t (_ : Unit) => l t) s () ∧
        A (l,s) = excursionInverseClockLeftV2 (fun t (_ : Unit) => l t) s () := by
  classical
  let q := TopologicalSpace.denseSeq NNReal
  let D := range q
  have hD : Dense D := TopologicalSpace.denseRange_denseSeq NNReal
  letI : Countable D := (Set.countable_range q).to_subtype
  let R (z : (NNReal → NNReal) × NNReal) : WithTop NNReal :=
    ⨅ t : D, if z.2 < z.1 t.val then (t.val : WithTop NNReal) else ⊤
  have hR : Measurable R := Measurable.iInf fun t =>
    Measurable.ite (measurableSet_lt measurable_snd
      ((measurable_pi_apply t.val).comp measurable_fst)) measurable_const measurable_const
  let A (z : (NNReal → NNReal) × NNReal) : WithTop NNReal :=
    ⨆ u : D, if u.val < z.2 then R (z.1,u.val) else 0
  have hA : Measurable A := Measurable.iSup fun u =>
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (hR.comp (measurable_fst.prodMk measurable_const)) measurable_const
  refine ⟨R,A,hR,hA,?_⟩
  intro l hl s
  let L (t : NNReal) (_ : Unit) := l t
  have hr (u : NNReal) : R (l,u) = excursionInverseClockV2 L u () :=
    (Bridges.inverseClockDenseTimeRepresentationV2 L () u D hD hl).symm
  refine ⟨hr s,?_⟩
  have hmono : Monotone (fun u => excursionInverseClockV2 L u ()) := by
    intro a b hab
    unfold excursionInverseClockV2
    apply sInf_le_sInf
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,hab.trans_lt hv,rfl⟩
  change A (l,s) = excursionInverseClockLeftV2 L s ()
  unfold excursionInverseClockLeftV2
  dsimp only [A]
  simp_rw [hr]
  split
  next h =>
    simp [h]
  next h =>
    apply le_antisymm
    · apply iSup_le
      intro u
      split
      · rename_i hu
        exact le_sSup ⟨u.val,hu,rfl⟩
      · exact zero_le
    · apply sSup_le
      rintro _ ⟨v,hv,rfl⟩
      obtain ⟨u,huD,hvu,hus⟩ := hD.exists_between hv
      have hh := le_iSup
        (fun a : D => if a.val < s then excursionInverseClockV2 L a.val () else 0)
          ⟨u,huD⟩
      simp only [hus,if_true] at hh
      exact (hmono hvu.le).trans hh
