-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.NonFund.lev_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:11:42.034318+00:00
-- url     : https://prove2.me/submissions/f9b9b2d6-9e18-49f6-a3f3-936cc4add433

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_aa.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterExists
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigen
import Definitions.hex_1f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusPowersStatement
import Definitions.hex_c6.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NonFundamentalEigenLeSquareAugmentation
import Theorems.hex_fc.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_GR_NonFund_lev_one
import Theorems.hex_59.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_GR_NonFund_lev_mul
import Theorems.hex_4a.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_GR_NonFund_lev_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.NonFund
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N)
namespace GlobalTheory.CompanionTheory.Ar.GR.NonFund
theorem _root_.solution {ι : Type} (s : Finset ι) (u : ι → N → C) (hu : ∀ i, u i ∈ augIdeal AA.carrier)
    (d : ι → ℕ) : Lev AA (∑ i ∈ s, d i) (∏ i ∈ s, u i ^ d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact lev_one AA
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact lev_mul AA (lev_pow AA (hu a) _) ih
end GlobalTheory.CompanionTheory.Ar.GR.NonFund
