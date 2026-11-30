-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.normalisedRightEnvelopeModification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:04:47.929129+00:00
-- url     : https://prove2.me/submissions/3f3237c9-f49c-40ed-a0b8-66131c5ca03d

import Theorems.hex_ab.hex_72.Thm_Kyprianou_Ch06_WorkerC_rightEnvelopeLocalEquality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Map
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A bounded-horizon coordinate law transfers all measurable
dense-coordinate identities. Its right envelope is a modification of
the canonical coordinate process at every deterministic time. -/
theorem solution {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (R : NNReal → Measure Omega) (Q : Measure (NNReal → E))
    (Y : NNReal → Omega → E) (hY : ∀ t, Measurable (Y t))
    (f : E → NNReal) (hf : Measurable f)
    (hLaw : ∀ H : NNReal,
      Q.map (fun z t => z (min t H)) =
        (R H).map (fun w t => Y (min t H) w))
    (hGood : ∀ H : NNReal, ∀ᵐ w ∂R H,
      Monotone (fun t => f (Y (min t H) w)) ∧
      ∀ t, ContinuousWithinAt (fun u => f (Y (min u H) w)) (Ici t) t)
    (d : Nat → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ i, a < d i ∧ d i < b) :
    ∀ t : NNReal,
      (fun z => sInf ((fun i => f (z (d i))) '' {i | t < d i}))
        =ᵐ[Q] (fun z => f (z t)) := by
  classical
  have transfer (H : NNReal) (C : (NNReal → E) → Prop)
      (hC : MeasurableSet {z | C z})
      (hR : ∀ᵐ w ∂R H, C (fun t => Y (min t H) w)) :
      ∀ᵐ z ∂Q, C (fun t => z (min t H)) := by
    have hmQ : Measurable (fun (z : NNReal → E) (t : NNReal) => z (min t H)) :=
      measurable_pi_lambda _ (fun t => measurable_pi_apply (min t H))
    have hmR : Measurable (fun w (t : NNReal) => Y (min t H) w) :=
      measurable_pi_lambda _ (fun t => hY (min t H))
    apply (ae_map_iff hmQ.aemeasurable hC).mp
    rw [hLaw H]
    exact (ae_map_iff hmR.aemeasurable hC).mpr hR
  intro t
  have hlower : ∀ᵐ z ∂Q, ∀ i : Nat, t < d i → f (z t) ≤ f (z (d i)) := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : t < d i
    · let C : (NNReal → E) → Prop := fun z => f (z t) ≤ f (z (d i))
      have hC : MeasurableSet {z | C z} :=
        measurableSet_le (hf.comp (measurable_pi_apply t)) (hf.comp (measurable_pi_apply (d i)))
      have h := transfer (d i) C hC (by
        filter_upwards [hGood (d i)] with w hw
        exact hw.1 hi.le)
      filter_upwards [h] with z hz _
      simpa [C,min_eq_left hi.le] using hz
    · exact ae_of_all _ (fun _ h => (hi h).elim)
  let H := t+1
  have htH : t < H := lt_add_of_pos_right _ zero_lt_one
  let J : Set Nat := {i | t < d i ∧ d i < H}
  let A : (NNReal → E) → NNReal :=
    fun z => sInf ((fun i => f (z (d i))) '' J)
  let C : (NNReal → E) → Prop := fun z => A z = f (z t)
  have hA : Measurable A :=
    Measurable.sInf (Set.to_countable J) (fun i _ => hf.comp (measurable_pi_apply (d i)))
  have hC : MeasurableSet {z | C z} :=
    measurableSet_eq_fun hA (hf.comp (measurable_pi_apply t))
  have hloc := transfer H C hC (by
    filter_upwards [hGood H] with w hw
    exact Kyprianou.Ch06.WorkerC.rightEnvelopeLocalEquality d hd
      (fun u => f (Y (min u H) w)) t H htH (hw.1.monotoneOn _)
      ((hw.2 t).mono (fun u hu => hu.1)))
  filter_upwards [hlower,hloc] with z hz hlocz
  have he : A (fun u => z (min u H)) = A z := by
    unfold A
    congr 1
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,hi,by simp only [min_eq_left hi.2.le]⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,hi,by simp only [min_eq_left hi.2.le]⟩
  change A (fun u => z (min u H)) = f (z (min t H)) at hlocz
  rw [he,min_eq_left htH.le] at hlocz
  have hn : ((fun i => f (z (d i))) '' J).Nonempty := by
    obtain ⟨i,hi,hj⟩ := hd t H htH
    exact ⟨f (z (d i)),i,⟨hi,hj⟩,rfl⟩
  change sInf ((fun i => f (z (d i))) '' {i | t < d i}) = f (z t)
  apply le_antisymm
  · rw [← hlocz]
    apply csInf_le_csInf' hn
    rintro x ⟨i,hi,rfl⟩
    exact ⟨i,hi.1,rfl⟩
  · apply le_csInf (hn.mono (image_mono (fun _ hi => hi.1)))
    rintro x ⟨i,hi,rfl⟩
    exact hz i hi
