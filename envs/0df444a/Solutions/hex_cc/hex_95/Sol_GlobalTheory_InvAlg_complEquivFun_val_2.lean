-- Prove2me | solution 2 for GlobalTheory.InvAlg.complEquivFun_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:23.88209+00:00
-- url     : https://prove2.me/submissions/de6390ff-8ee7-49eb-9658-f092f28fae30

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPowCompAdicCompletionMapToQuotientPow
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionRingInjectiveInvariantsOfModule
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.InvAlg
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (J : Ideal A)
theorem solution (x : AdicCompletion J B) (n : ℕ) :
    (complEquivFun J x).val n = levelEquiv J n (x.val n) := by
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
  | (try unfold complEquivFun; try unfold val; try unfold levelEquiv; first | rfl | simp_all | ring | omega | grind | aesop)
