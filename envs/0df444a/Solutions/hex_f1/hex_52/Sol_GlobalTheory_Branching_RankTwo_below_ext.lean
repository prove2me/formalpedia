-- Prove2me | solution 1 for GlobalTheory.Branching.RankTwo.below_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:57:06.87913+00:00
-- url     : https://prove2.me/submissions/a6ce1444-cfca-4f5e-a21b-37f911b1a51f

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BranchingRankTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
noncomputable section
open GlobalTheory GlobalTheory.Branching GlobalTheory.Branching.RankTwo
variable {H : Type} [Group H] {ι : H →* GL (Fin 1) ℂ}
namespace GlobalTheory.Branching.RankTwo
theorem _root_.solution {lam : DomWeight 2} {mu nu : Below h12 lam} (h : mu.1.w 0 = nu.1.w 0) : mu = nu := by
  obtain ⟨⟨w, hw⟩, h1⟩ := mu
  obtain ⟨⟨w', hw'⟩, h2⟩ := nu
  have : w = w' := funext fun i => by rw [Subsingleton.elim i 0]; exact h
  subst this
  rfl
end GlobalTheory.Branching.RankTwo
