-- Prove2me | solution 3 for ReciprocityTheory.Gal.valuation_natCast_le_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:30:22.699483+00:00
-- url     : https://prove2.me/submissions/091b880b-91f8-4222-8398-0066086e9c58

import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_ab.hex_2d.Def_ReciprocityTheory_GaloisValuations_GlobalA
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open ReciprocityTheory ReciprocityTheory.Gal
open Formalism.ConjugateSelfDual
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
theorem solution (A : ValuationSubring (Ω)) (n : ℕ) :
    A.valuation (n : Ω) ≤ 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
