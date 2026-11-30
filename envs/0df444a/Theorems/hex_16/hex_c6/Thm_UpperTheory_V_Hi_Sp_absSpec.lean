-- Prove2me | Theorems.hex_16.hex_c6.Thm_UpperTheory_V_Hi_Sp_absSpec
-- name    : UpperTheory.V.Hi.Sp.absSpec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:49.973187+00:00
-- url     : https://prove2.me/theorems/16c6c4e0-1920-5df8-ade7-b575fcaa653e
-- title:
--   Sp: abs Spec
-- statement:
--   The Sp construction uses the abs Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckeFixedLevelSpaces/FreeMap.lean#L425-L587
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckeFixedLevelSpaces/FreeMap.lean#L425-L587

import Definitions.hex_8a.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeFixedLevelSpaces_SpIntMulVec
import Definitions.hex_e2.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlOrd
import Definitions.hex_4e.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_ClFinMulVec
import Definitions.hex_72.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdBCMapOrd
import Definitions.hex_7c.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_FnIndep
import Definitions.hex_91.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpNat
import Definitions.hex_bc.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeFixedLevelSpaces_FreeMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Sp
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp)

theorem UpperTheory.V.Hi.Sp.absSpec {A O Ω : Type} [CommRing A] [IsCNL A] [CommRing O] [IsDomain O] [IsCNL O] [Field Ω] [IsAlgClosed Ω]
    [Algebra A O] [Algebra O Ω] [Algebra A Ω] [IsScalarTower A O Ω] [IsLocalHom (algebraMap A O)]
    (hinj : Function.Injective (algebraMap O Ω)) (W : WtRep X.I O Ω) {m : ℕ} (τ : X.Ub →* GL (Fin m) A) (θ : X.I.T →* Aˣ)
    (hθ : X.I.ContChar θ) (φ : X.I.T →* Oˣ) (c : ℕ) (hc : W.c0 ≤ c) (hφ : ∀ t : X.I.T, (t : Gp) ∈ X.I.Tc c → φ t = 1)
    (hχ : ∀ t : X.I.T, algebraMap A Ω (θ t) = algebraMap O Ω (φ t) * W.χ ⟨t, X.I.T_le t.2⟩)
    {Λ : Type} (U : Λ → Subgroup X.Ub) (hdir : ∀ a b, ∃ k, U k ≤ U a ∧ U k ≤ U b) (hfin : ∀ a, X.FinLevel (U a))
    (hfree : ∀ a, X.Free τ θ (U a)) (τ' : X.Ub →* GL (Fin m) Ω)
    (hτ' : τ' = (Matrix.GeneralLinearGroup.map (algebraMap A Ω)).comp τ) (φ' : X.I.T →* Ωˣ)
    (hφ' : φ' = (Units.map (algebraMap O Ω).toMonoidHom).comp φ) :
    (∀ K e, c ≤ e → FiniteDimensional Ω (X.Cl τ' W.ξ (U K) e φ') ∧
      (∀ a : X.I.P, (∀ F ∈ X.Cl τ' W.ξ (U K) e φ', X.UF m W a F ∈ X.Cl τ' W.ξ (U K) e φ') ∧
        ∀ F ∈ X.Cl τ' W.ξ (U K) e φ', F ≠ 0 → ∀ μ : Ω, X.UF m W a F = μ • F → IsIntegral O μ) ∧
      ∀ (κ : Type) [Fintype κ] (u : κ → X.Ub), ∀ F ∈ X.Cl τ' W.ξ (U K) e φ', F ≠ 0 → ∀ μ : Ω,
        (∑ q, X.raF (W.d + 1) τ' (u q)) F = μ • F → IsIntegral O μ) ∧
    ∃ sp : X.Fn A m → Fin m → X.Fn Ω (W.d + 1),
      (∀ K, ∀ f ∈ X.Ord τ θ (U K), ∀ f' ∈ X.Ord τ θ (U K), sp (f + f') = sp f + sp f') ∧
      (∀ K, ∀ f ∈ X.Ord τ θ (U K), ∀ b : A, sp (b • f) = algebraMap A Ω b • sp f) ∧
      (∀ K e, c ≤ e → Submodule.span Ω (sp '' X.Ord τ θ (U K)) = X.ClOrd W τ' (U K) e φ') ∧
      (∀ K (κ : Type) (b : Module.Basis κ A (X.Ord τ θ (U K))), LinearIndependent Ω fun i => sp (b i)) ∧
      (∀ K (a : X.I.P), ∀ f ∈ X.Ord τ θ (U K), sp (X.U A m a f) = X.UF m W a (sp f)) ∧
      ∀ K K' (κ : Type) [Fintype κ] (u : κ → X.Ub),
        (∀ F ∈ fixd (X.raF (W.d + 1) τ') (U K), (∑ q, X.raF (W.d + 1) τ' (u q)) F ∈ fixd (X.raF (W.d + 1) τ') (U K')) →
        ∀ f ∈ X.Ord τ θ (U K), sp ((∑ q, X.ra τ (u q)) f) = (∑ q, X.raF (W.d + 1) τ' (u q)) (sp f) := by sorry
