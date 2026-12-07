-- Prove2me | Theorems.hex_1f.hex_24.Thm_UpperTheory_V_Pa_Lev_OpP_spPart
-- name    : UpperTheory.V.Pa.Lev.OpP.spPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:14.353646+00:00
-- url     : https://prove2.me/theorems/1f24cf27-699c-5ea5-98b3-597a076069b4
-- title:
--   Op P: sp Part
-- statement:
--   The Op P construction uses the sp Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/OpParts.lean#L552-L685
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/OpParts.lean#L552-L685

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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

theorem UpperTheory.V.Pa.Lev.OpP.spPart {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    {B M : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] [Algebra Λ B]
    [IsLocalHom (algebraMap Λ B)] [AddCommGroup M] [Module B M] [Module Λ M] [IsScalarTower Λ B M] [Module.Finite Λ M]
    {q n : ℕ} (P : Fin q → Polynomial B) (hm : ∀ j, (P j).Monic) (hd : ∀ j, (P j).natDegree = n)
    {R W : Type} [CommRing R] [Algebra Λ R] [AddCommGroup W] [Module R W] [Module Λ W] [IsScalarTower Λ R W]
    (β : R →+* B) (hβ : ∀ c, β (algebraMap Λ R c) = algebraMap Λ B c) (ut : Fin q × Fin n → R) (ub : Fin q → Fin n → B)
    (hub : ∀ j i, ub j i = β (ut (j, i)))
    (act : PU R q n →ₐ[R] Module.End R W) (f : PU R q n) (h : TwoMaps (M := M) β P act f) :
    Module.Finite Λ (Sp P ub ⊗[B] M) ∧
    (∀ p (k : ℕ) (z : Sp P ub ⊗[B] M), ∃ d : ℕ, Sp.mk P ub (MvPowerSeries.X p) ^ d • z ∈
      (maximalIdeal Λ ^ k • ⊤ : Submodule Λ (Sp P ub ⊗[B] M))) ∧
    ∃ (η : PU R q n →+* Sp P ub) (φ : Sp P ub ⊗[B] M →+ W) (ψ : W →+ Sp P ub ⊗[B] M),
      (∀ a, η (MvPolynomial.C a) = algebraMap B _ (β a)) ∧ (∀ j i, η (MvPolynomial.X (j, i)) = Sp.u P ub j i) ∧
      (∀ t z, φ (η t • z) = act t (φ z)) ∧ (∀ t v, ψ (act t v) = η t • ψ v) ∧ (∀ z, ψ (φ z) = η f • z) ∧
      (∀ z, φ z ∈ topNil (maximalIdeal Λ) fun p => (act (MvPolynomial.X p - MvPolynomial.C (ut p))).restrictScalars Λ) ∧
      ∀ v ∈ topNil (maximalIdeal Λ) fun p => (act (MvPolynomial.X p - MvPolynomial.C (ut p))).restrictScalars Λ,
        φ (ψ v) = act f v := by sorry
