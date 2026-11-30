-- Prove2me | Theorems.hex_2e.hex_4a.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_finite_of_torsion
-- name    : GlobalTheory.CompanionTheory.GrowthOfInvariants.finite_of_torsion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:00:13.940161+00:00
-- url     : https://prove2.me/theorems/2e4a27fa-5b18-5170-95e7-9ffc5faaed0d
-- title:
--   Growth Of Invariants: finite of torsion
-- statement:
--   The Growth Of Invariants construction uses the finite of torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/GrowthGaloisInvariantsModPrimePowerLattice.lean#L109-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/GrowthGaloisInvariantsModPrimePowerLattice.lean#L109-L143

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_87.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSmulMemBis
import Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrowthOfInvariants

theorem GlobalTheory.CompanionTheory.GrowthOfInvariants.finite_of_torsion {O H : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [AddCommGroup H] [Module O H] [Module.Finite O H] {ϖ : O} (hϖ : Irreducible ϖ)
    (hq : Finite (O ⧸ Ideal.span {ϖ})) (R : Submodule O H)
    (hR : ∀ y ∈ R, ∃ a : O, a ≠ 0 ∧ a • y = 0) : Finite R := by sorry
