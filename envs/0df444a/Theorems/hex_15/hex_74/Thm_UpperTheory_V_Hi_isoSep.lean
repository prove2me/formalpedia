-- Prove2me | Theorems.hex_15.hex_74.Thm_UpperTheory_V_Hi_isoSep
-- name    : UpperTheory.V.Hi.isoSep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:28:06.163023+00:00
-- url     : https://prove2.me/theorems/1574d732-31b9-5422-8c87-c327ada3c819
-- title:
--   Hi: iso Sep
-- statement:
--   The Hi construction uses the iso Sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IsoSep.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IsoSep.lean#L10-L14

import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib
import Definitions.hex_aa.hex_b1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsoSeparation
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IsoSep
import Theorems.hex_3c.hex_f2.Thm_UpperTheory_Reformulated_B_IsoSeparation_isoSep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V UpperTheory.V.Hi

theorem UpperTheory.V.Hi.isoSep :
    ∀ {H M : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup M] [Module ℂ M]
        {ρ : Representation ℂ H M} {Y : Submodule ℂ M} {σ : SmIrr H}, IsoSum ρ Y σ → ∀ {F : M}, F ∈ Y → F ≠ 0 →
        ∃ p : M →ₗ[ℂ] σ.V, (∀ g, ∀ y ∈ Y, p (ρ g y) = σ.ρ g (p y)) ∧ p F ≠ 0 := by sorry
