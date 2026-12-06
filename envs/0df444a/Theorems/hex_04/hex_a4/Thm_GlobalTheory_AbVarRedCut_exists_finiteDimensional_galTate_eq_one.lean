-- Prove2me | Theorems.hex_04.hex_a4.Thm_GlobalTheory_AbVarRedCut_exists_finiteDimensional_galTate_eq_one
-- name    : GlobalTheory.AbVarRedCut.exists_finiteDimensional_galTate_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:18:49.539283+00:00
-- url     : https://prove2.me/theorems/04a430b4-35df-5938-9b14-a8ea1c8639f1
-- title:
--   Ab Var Red Cut: exists finite Dimensional gal Tate eq one
-- statement:
--   The Ab Var Red Cut construction uses the exists finite Dimensional gal Tate eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteExtensionKillingFiniteTateModuleImag.lean#L12-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteExtensionKillingFiniteTateModuleImag.lean#L12-L41

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_fd.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetFixingPointLocallyFiniteTypeStatement
import Definitions.hex_63.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionKillingFiniteTateModuleImag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbVarRedCut

theorem GlobalTheory.AbVarRedCut.exists_finiteDimensional_galTate_eq_one : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A], LocallyOfFiniteType A.hom →
    ∀ (l : ℕ) [Fact l.Prime] (I : Set (Ω ≃ₐ[K] Ω)), (galTate A l '' I).Finite →
      ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧
        ∀ σ ∈ I, (∀ a ∈ L, σ a = a) → galTate A l σ = 1 := by sorry
