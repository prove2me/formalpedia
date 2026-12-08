-- Prove2me | solution 3 for GlobalTheory.CongW.TypeExists.powChar_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:49:52.172601+00:00
-- url     : https://prove2.me/submissions/09655768-0b54-425e-9d1e-d852b293f48e

import Mathlib
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIntegralOpW
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_c2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixNoInvariantSubspaceFiniteFieldStatement
import Definitions.hex_04.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAddHomZmodPrimePowOneOfNotIsUnitStatement
import Definitions.hex_20.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCongruenceKernelTraceCharacterStatement
import Definitions.hex_f3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruencePrimePowTorsionFreeStatement
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralUnitPairingOfIrreducibleReductionAStatement
import Definitions.hex_b1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JacquetModuleCoinvariantsSubsingletonOfCharConjStatement
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentRadicalFlagStabilizerStatement
import Definitions.hex_c9.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmalStatement
import Definitions.hex_34.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponentEigenvectorSplitPlaceStatement
import Definitions.hex_09.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionFreeSurjZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongW Formalism.UG
open Matrix
open GlobalTheory GlobalTheory.CongW GlobalTheory.CongW.TypeExists
variable {R : Type} [CommRing R]
theorem solution (n : ℕ) [NeZero n] (ζ : ℂˣ) (hζ : ζ ^ n = 1) (x : Multiplicative (ZMod n)) :
    powChar n ζ hζ x = ζ ^ (Multiplicative.toAdd x).val := by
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
  | (try unfold powChar; try unfold Multiplicative.toAdd; try unfold val; first | rfl | simp_all | ring | omega | grind | aesop)
