-- Prove2me | Theorems.hex_3f.hex_c5.Thm_GlobalTheory_GrowthOfInvariants_growth_core
-- name    : GlobalTheory.GrowthOfInvariants.growth_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:48:46.340815+00:00
-- url     : https://prove2.me/theorems/3fc5eb6b-2694-55ca-83c8-4aa98577ae3b
-- title:
--   Growth Of Invariants: growth core
-- statement:
--   The Growth Of Invariants construction uses the growth core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GrowthGaloisInvariantsModPrimePowerLattice.lean#L156-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GrowthGaloisInvariantsModPrimePowerLattice.lean#L156-L305

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTail
import Definitions.hex_c3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetFixedMemInvariants
import Definitions.hex_c6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrowthGaloisInvariantsModPrimePowerLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.GrowthOfInvariants
open Pointwise

theorem GlobalTheory.GrowthOfInvariants.growth_core {G LL O V : Type} [Group G] [Field LL] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra O LL] [IsFractionRing O LL] [AddCommGroup V]
    [Module LL V] [Module O V] [IsScalarTower O LL V] [FiniteDimensional LL V]
    (ρ : Representation LL G V) (LA : Lattice (O := O) ρ) (a : O) (ha0 : a ≠ 0)
    (hfinq : ∀ n : ℕ, Finite (O ⧸ Ideal.span {a ^ n})) :
    ∃ C : ℕ, 0 < C ∧ ∀ (r : ℕ) (hI : StableSub LA (Ideal.span {a ^ r} • ⊤ : Submodule O ↥LA.T)),
      Nat.card (O ⧸ Ideal.span {a}) ^ (r * finrank LL ↥(H0V ρ)) ≤
        Nat.card {x : ↥LA.T ⧸ (Ideal.span {a ^ r} • ⊤ : Submodule O ↥LA.T) //
          ∀ g, actQ LA _ hI g x = x} ∧
      Nat.card {x : ↥LA.T ⧸ (Ideal.span {a ^ r} • ⊤ : Submodule O ↥LA.T) //
          ∀ g, actQ LA _ hI g x = x} ≤
        C * Nat.card (O ⧸ Ideal.span {a}) ^ (r * finrank LL ↥(H0V ρ)) := by sorry
