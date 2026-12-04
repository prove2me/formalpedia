-- Prove2me | Theorems.hex_18.hex_30.Thm_DiscreteGroups_sglob_DzRed_exists_functional_ne
-- name    : DiscreteGroups.sglob.DzRed.exists_functional_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:55:18.815795+00:00
-- url     : https://prove2.me/theorems/18304592-8ec0-5c2e-b48e-dab4d62987d7
-- title:
--   Dz Red: exists functional ne
-- statement:
--   The Dz Red construction uses the exists functional ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsFunctionalNe.lean#L17-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsFunctionalNe.lean#L17-L66

import Mathlib
import Definitions.hex_66.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedLift
import Definitions.hex_92.hex_6a.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsFunctionalNe
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker GroundTheory.Automorphic
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
  {ψ₀ : AddChar (ZMod g) Circle} {ψ : AddChar (w.adicCompletion E) Circle}
include hi

theorem DiscreteGroups.sglob.DzRed.exists_functional_ne (hψ : ∀ x : ℤ_[g], ψ (i (x : ℚ_[g])) = ψ₀ (PadicInt.toZMod x)) (h0 : ψ₀ ≠ 1) {n : ℕ}
    (τ : FDRep ℂ (Gn g n)) (hτ : IsCusp τ.character) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V) (hirr : π.IsIrreducible) (φ : τ →ₗ[ℂ] V)
    (hφ : ∀ (κ : GL (Fin n) ℤ_[g]) (x : τ),
      φ (τ.ρ (red g n κ) x) = π (Matrix.GeneralLinearGroup.map i.toRingHom (inc g n κ)) (φ x))
    (hφ0 : φ ≠ 0) (L : Module.Dual ℂ V) (hL : IsFunctional ψ π L) (hL0 : L ≠ 0) :
    ∃ L' : Module.Dual ℂ V, IsFunctional ψ π L' ∧ ∃ x : τ, L' (φ x) ≠ 0 := by sorry
