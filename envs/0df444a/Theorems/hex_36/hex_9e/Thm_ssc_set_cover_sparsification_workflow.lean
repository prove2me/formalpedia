-- Prove2me | Theorems.hex_36.hex_9e.Thm_ssc_set_cover_sparsification_workflow
-- name    : ssc_set_cover_sparsification_workflow
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:31:25.637213+00:00
-- url     : https://prove2.me/theorems/369e7d57-d75a-5def-9943-e80e302aab2f
-- title:
--   Streaming Set Cover sparsification with physical resource bounds
-- statement:
--   The finite-stack program calls the canonical membership machine and passes each sparse instance to a client. Its time is polynomial times the sum of the squared small-family count times two to the power k ell and the client workload. Its space is polynomial.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4.1, Lemma 4.1

import Definitions.hex_d6.hex_be.Def_SscCoverStream
open Ssc Ssc.D1 Ssc.WordCode Ssc.TapeTask

theorem ssc_set_cover_sparsification_workflow (V : TapeTask.Program) (v : ℕ) (alu : BinaryMagnitude.Sound) :
    ∃e,∀{n m k ell q B cost : ℕ} (sets : Fin m→Finset (Fin n)) (env seed : List Bool)
      (f : FamilyFold.Update m) (valid : List Bool→Prop),
      2≤B → (CoverQueryTask.context sets).length≤B → env.length≤B → n≤B → m≤B → ell≤B → q≤B →
      (∀j,(sets j).card≤k) → 0<cost → valid seed → (∀a,valid a → a.length≤B) →
      let G := small (CoverStream.family sets) ell
      (∀C∈CoverStream.instances sets ell q,∀a,valid a → valid (f a C) ∧
        Executes V v B cost (threeWords env (SetMask.write C) a) (threeWords env (SetMask.write C) (f a C))) →
      let cfg := CoverStream.config sets ell q env
      let out := (CoverStream.instances sets ell q).foldl f seed
      Executes (SparseFold.program (CanonicalTask.test alu) V alu) e B (G.card^2*2^(k*ell)+G.card*cost)
        (threeWords cfg (SetMask.write (∅:Finset (Fin m))) seed) (threeWords cfg [] out) ∧ valid out := by sorry
