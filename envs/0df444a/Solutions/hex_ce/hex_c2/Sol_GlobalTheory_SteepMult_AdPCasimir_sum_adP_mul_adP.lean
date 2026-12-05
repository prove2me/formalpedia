-- Prove2me | solution 1 for GlobalTheory.SteepMult.AdPCasimir.sum_adP_mul_adP
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:41:17.059184+00:00
-- url     : https://prove2.me/submissions/149ec0c2-906c-4042-a80e-38d6291eb3df

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_5b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonality
import Theorems.hex_63.hex_73.Thm_GlobalTheory_SteepMult_AdPCasimir_adP_Eab_eq
import Theorems.hex_0b.hex_25.Thm_GlobalTheory_SteepMult_AdPCasimir_star_adP
import Theorems.hex_ab.hex_d8.Thm_GlobalTheory_SteepMult_AdPCasimir_sum_point
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.AdPCasimir
variable {R S : ℕ}
theorem solution (R S : ℕ) (z w : NC R S) :
    ∑ a : Ix R S, ∑ b : Ix R S, (if sameBlock a b then
      ∑ y : NC R S, (starRingEnd ℂ) (adP (Eab b a) y z) * adP (Eab b a) y w else 0)
      = if z = w then ((R + S : ℕ) : ℂ) else 0 := by
  simp only [star_adP]
  simp only [adP_Eab_eq, sub_mul, mul_sub, Finset.sum_sub_distrib, sum_point]
  obtain ⟨⟨z1, z2⟩, hz⟩ := z
  obtain ⟨⟨w1, w2⟩, hw⟩ := w
  simp only [Subtype.mk.injEq, Prod.mk.injEq]
  rcases z1 with z1 | z1 <;> rcases z2 with z2 | z2 <;> rcases w1 with w1 | w1 <;> rcases w2 with w2 | w2 <;>
    first
    | exact absurd trivial hz
    | exact absurd trivial hw
    | skip
  all_goals
    simp [Fintype.sum_sum_type, Formalism.BasicNotions.TH.sameBlock, Finset.sum_add_distrib]
  all_goals
    by_cases h1 : z1 = w1 <;> by_cases h2 : z2 = w2 <;> simp [h1, h2, eq_comm, add_comm]
