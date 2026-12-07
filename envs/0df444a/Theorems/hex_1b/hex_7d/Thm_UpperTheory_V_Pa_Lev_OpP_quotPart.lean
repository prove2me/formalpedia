-- Prove2me | Theorems.hex_1b.hex_7d.Thm_UpperTheory_V_Pa_Lev_OpP_quotPart
-- name    : UpperTheory.V.Pa.Lev.OpP.quotPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:51.480159+00:00
-- url     : https://prove2.me/theorems/1b7d7d47-9af7-5c79-9a72-9b4a6317890b
-- title:
--   Op P: quot Part
-- statement:
--   The Op P construction uses the quot Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/OpParts.lean#L276-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/OpParts.lean#L276-L429

import Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
import Definitions.hex_c8.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_PsModule
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_PsLinSmall
import Definitions.hex_81.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_SpLocIdem
import Definitions.hex_ba.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_FreeSummand
import Definitions.hex_d7.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilMapMem
import Definitions.hex_6b.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_ChiApi
import Definitions.hex_2a.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_PairMap
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_8e.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_OpParts
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Pa UpperTheory.V.Pa.Lev UpperTheory.V.Pa.Lev.OpP

theorem UpperTheory.V.Pa.Lev.OpP.quotPart {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    {R σ S M W N : Type} [CommRing R] [Algebra Λ R] [CommRing S] [AddCommGroup M] [Module R M] [Module Λ M]
    [IsScalarTower Λ R M] [Module.Finite Λ M] [AddCommGroup W] [Module R W] [Module Λ W] [IsScalarTower Λ R W]
    [AddCommGroup N] [Module S N] [Module Λ N]
    (act1 : MvPolynomial (σ ⊕ σ) R →ₐ[R] Module.End R M) (actw : MvPolynomial σ R →ₐ[R] Module.End R W)
    (tr : M →ₗ[R] W) (hsurj : Function.Surjective tr)
    (hker : LinearMap.ker tr = ⨆ p : σ, LinearMap.range (act1 (MvPolynomial.X (.inr p))))
    (hu : ∀ p m, tr (act1 (MvPolynomial.X (.inl p)) m) = actw (MvPolynomial.X p) (tr m)) (ut : σ → R)
    (ev : MvPolynomial (σ ⊕ σ) R →+* S) (i : N →ₗ[Λ] M) (pr : M →ₗ[Λ] N) (hpi : ∀ x, pr (i x) = x)
    (hi : ∀ t x, i (ev t • x) = act1 t (i x)) (hpr : ∀ t m, pr (act1 t m) = ev t • pr m)
    (hr : LinearMap.range i = topNil (maximalIdeal Λ)
      fun s => (act1 (MvPolynomial.X s - MvPolynomial.C (Sum.elim ut 0 s))).restrictScalars Λ)
    (y : σ → S) (hy : ∀ p, y p = ev (MvPolynomial.X (.inr p))) :
    ∃ (j : (N ⧸ (Ideal.span (Set.range y) • ⊤ : Submodule S N)) →+ W)
      (κ : W →+ N ⧸ (Ideal.span (Set.range y) • ⊤ : Submodule S N)),
      (∀ t x, j (ev (MvPolynomial.rename Sum.inl t) • x) = actw t (j x)) ∧
      (∀ t v, κ (actw t v) = ev (MvPolynomial.rename Sum.inl t) • κ v) ∧ (∀ x, κ (j x) = x) ∧
      ∀ v, v ∈ topNil (maximalIdeal Λ) (fun p => (actw (MvPolynomial.X p - MvPolynomial.C (ut p))).restrictScalars Λ) ↔
        ∃ x, j x = v := by sorry
