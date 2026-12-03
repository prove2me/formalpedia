-- Prove2me | solution 1 for SymmetricPSM1041.ORLowerBound.protocol_induces_cube_system
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:16:06.906791+00:00
-- url     : https://prove2.me/submissions/18f53e6a-f5b7-485a-b7b9-3df0af3ef59f

import Mathlib
import Definitions.hex_9c.hex_29.Def_SymmetricPSM1041_ORLowerBound_CubeSystems

open SymmetricPSM1041.ORLowerBound

theorem solution {n : ℕ} (f : (Fin n → Bool) → Bool)
    (P : PSM (Fin n)) (hc : PerfectCorrect P f) (hp : SupportPrivate P f) :
    IsCubeSystem f (protocolCubes P) (protocolOutputSupports P f) := by
  classical
  refine ⟨Set.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro v hv0 hv1
    rcases hv0 with ⟨x, r, hx, hex⟩
    rcases hv1 with ⟨y, s, hy, hey⟩
    have hxy : f x = f y :=
      (hc x r).symm.trans ((congrArg P.decode (hex.trans hey.symm)).trans (hc y s))
    rw [hx, hy] at hxy
    cases hxy
  · let r : Fin P.seedCount := ⟨0, P.seedCount_pos⟩
    exact ⟨fun i b => P.message i b r, ⟨r, rfl⟩⟩
  · intro Q hQ b S
    rcases hQ with ⟨r, rfl⟩
    change f (characteristic S) = b ↔
      ∃ x s, f x = b ∧ transcript P x s = transcript P (characteristic S) r
    constructor
    · intro h
      exact ⟨characteristic S, r, h, rfl⟩
    · rintro ⟨x, s, hx, he⟩
      have hdec := congrArg P.decode he
      rw [hc x s, hc (characteristic S) r] at hdec
      exact hdec.symm.trans hx
  · intro b v hv S hS
    rcases hv with ⟨x, r, hx, he⟩
    have heq : transcriptSupport P x = transcriptSupport P (characteristic S) :=
      hp x (characteristic S) (hx.trans hS.symm)
    have hmem : v ∈ transcriptSupport P x := ⟨r, he⟩
    rw [heq] at hmem
    rcases hmem with ⟨s, hs⟩
    exact ⟨fun i b => P.message i b s, ⟨s, rfl⟩, hs⟩
