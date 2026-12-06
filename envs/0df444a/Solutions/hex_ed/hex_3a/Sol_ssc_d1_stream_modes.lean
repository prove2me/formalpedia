-- Prove2me | solution 1 for ssc_d1_stream_modes
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:48.519262+00:00
-- url     : https://prove2.me/submissions/3433f318-6cfa-4cfb-8df8-d08c422f6979

import Definitions.hex_d6.hex_39.Def_SscModeEnumeration


theorem solution {σ : Type} (emit : σ → List ℕ → σ) (tiers : List ℕ) (budget : ℕ)
    (revPath : List ℕ) (acc : σ) :
    Ssc.D1.visitExponents emit tiers budget revPath acc =
      (Ssc.D1.exponentLists tiers budget).foldl (fun a xs => emit a (revPath.reverse ++ xs)) acc := by
  induction tiers generalizing budget revPath acc with
  | nil => simp [Ssc.D1.visitExponents,Ssc.D1.exponentLists]
  | cons j rest ih =>
    simp only [Ssc.D1.visitExponents,Ssc.D1.exponentLists,List.foldl_flatMap,List.foldl_map]
    congr 1
    funext a x
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]
