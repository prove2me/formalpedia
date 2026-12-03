-- Prove2me | solution 1 for SymmetricPSM1041.ORLowerBound.Supplement.no_consistent_coloring_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:06:49.800368+00:00
-- url     : https://prove2.me/submissions/ca922f45-8d09-4e4a-a71c-37e88a5d7a6e

import Mathlib
import Definitions.hex_8b.hex_ba.Def_SymmetricPSM1041_ORLowerBound_CostsRestrictions
import Definitions.hex_7d.hex_03.Def_SymmetricPSM1041_ORLowerBound_Supplement_ColoringsSubfunctions

open SymmetricPSM1041.ORLowerBound
open SymmetricPSM1041.ORLowerBound.Supplement

theorem solution {n : ℕ} (f : (Fin n → Bool) → Bool)
    (K : ℕ) (hK : 0 < K) (b : Bool)
    (hno : ¬ ∃ α : (Fin n → Bool) → Fin n → Fin K,
      IsConsistentColoringFamily f K b α) :
    ∀ P : PSM (Fin n), (∀ i, (localAlphabet P i).card ≤ K) →
      ¬ (PerfectCorrect P f ∧ SupportPrivate P f) := by
  classical
  intro P hbound hgood
  rcases hgood with ⟨hcorr, hpriv⟩
  apply hno
  let r0 : Fin P.seedCount := ⟨0, P.seedCount_pos⟩
  let msg (i : Fin n) (c : Bool) (r : Fin P.seedCount) :
      ↥(localAlphabet P i) :=
    ⟨(P.message i c r).val, by
      exact Finset.mem_image.mpr ⟨(c, r), Finset.mem_univ _, rfl⟩⟩
  let encode (i : Fin n) (w : ↥(localAlphabet P i)) : Fin K :=
    Fin.castLE (hbound i) ((localAlphabet P i).equivFin w)
  have encode_inj (i : Fin n) : Function.Injective (encode i) := by
    intro u v h
    apply (localAlphabet P i).equivFin.injective
    apply Fin.ext
    exact congrArg (fun q : Fin K => q.val) h
  by_cases hex : ∃ x : Fin n → Bool, f x = b
  · rcases hex with ⟨x0, hx0⟩
    have hs : ∀ x : Fin n → Bool, f x = b →
        ∃ r : Fin P.seedCount, transcript P x r = transcript P x0 r0 := by
      intro x hx
      have hmem : transcript P x0 r0 ∈ transcriptSupport P x0 := ⟨r0, rfl⟩
      rw [hpriv x0 x (hx0.trans hx.symm)] at hmem
      exact hmem
    let seed (x : Fin n → Bool) : Fin P.seedCount :=
      if hx : f x = b then Classical.choose (hs x hx) else r0
    have seed_spec (x : Fin n → Bool) (hx : f x = b) :
        transcript P x (seed x) = transcript P x0 r0 := by
      dsimp only [seed]
      rw [dif_pos hx]
      exact Classical.choose_spec (hs x hx)
    let α : (Fin n → Bool) → Fin n → Fin K :=
      fun x i => encode i (msg i (!(x i)) (seed x))
    refine ⟨α, ?_⟩
    intro x y hx hy z hz
    have heq : transcript P (fun i => xor (x i) (z i)) (seed x) =
        transcript P (fun i => xor (y i) (z i)) (seed y) := by
      funext i
      apply Subtype.ext
      by_cases hzi : z i = true
      · have he := encode_inj i (hz i hzi)
        have hm := congrArg Subtype.val he
        simpa only [transcript, msg, hzi, Bool.xor_true] using hm
      · have hzf : z i = false := Bool.eq_false_iff.mpr hzi
        have hm := congrArg (fun t : Transcript P => (t i).val)
          ((seed_spec x hx).trans (seed_spec y hy).symm)
        simpa only [transcript, hzf, Bool.xor_false] using hm
    calc
      f (fun i => xor (x i) (z i)) =
          P.decode (transcript P (fun i => xor (x i) (z i)) (seed x)) :=
        (hcorr _ _).symm
      _ = P.decode (transcript P (fun i => xor (y i) (z i)) (seed y)) :=
        congrArg P.decode heq
      _ = f (fun i => xor (y i) (z i)) := hcorr _ _
  · refine ⟨fun _ _ => ⟨0, hK⟩, ?_⟩
    intro x y hx hy z hz
    exact (hex ⟨x, hx⟩).elim
