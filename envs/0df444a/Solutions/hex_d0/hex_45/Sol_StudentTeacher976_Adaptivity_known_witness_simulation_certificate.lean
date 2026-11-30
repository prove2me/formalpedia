-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.known_witness_simulation_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:57:53.516138+00:00
-- url     : https://prove2.me/submissions/c563c031-ae94-418a-a5a4-fc8268e94ddd

import Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation
set_option autoImplicit false
open StudentTeacher976.Adaptivity

/-- A positive simulation result contains a checked witness at a visited round. -/
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit : Word → Word)
    (budget t : ℕ) (Z : List TupleReply)
    (h : AdviceRecognizer.recognizes W f q X x wit budget t Z = true) :
    ∃ s, s < budget ∧ ∃ extra : List TupleReply, extra.length = s ∧
      ∃ Y ∈ normalize W f X (t+s) ((Z++extra).map fun z => List.replicate q z),
        ValidWitness W x (Y.getD (X.idxOf x) []) := by
  induction budget generalizing t Z with
  | zero => simp [AdviceRecognizer.recognizes] at h
  | succ b ih =>
    classical
    rw [AdviceRecognizer.recognizes] at h
    dsimp only at h
    split at h
    · rename_i hw
      obtain ⟨Y,hY,hvalid⟩ := hw
      refine ⟨0, by omega, [], rfl, Y, ?_, hvalid⟩
      simpa using hY
    · split at h
      · cases h
      · rename_i z hz
        obtain ⟨s,hs,extra,he,Y,hY,hvalid⟩ := ih _ _ h
        refine ⟨s+1, by omega, z::extra, ?_, Y, ?_, hvalid⟩
        · simp [he]
        · simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hY
