-- Prove2me | Theorems.hex_0a.hex_05.Thm_DiscreteGroups_sglob_DzRed_FR_supp
-- name    : DiscreteGroups.sglob.DzRed.FR_supp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:58:09.676272+00:00
-- url     : https://prove2.me/theorems/0a05d397-768a-5699-8154-92963c224365
-- title:
--   Dz Red: FR supp
-- statement:
--   The Dz Red construction uses the FR supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/FLRight.lean#L55-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/FLRight.lean#L55-L71

import Mathlib
import Definitions.hex_44.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedF
import Definitions.hex_3c.hex_81.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoKO
import Definitions.hex_91.hex_d0.Def_Development_DiscreteGroups_GlobalIrreducibility_FLRight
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
  GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
  {ψ₀ : AddChar (ZMod g) Circle} {ψ : AddChar (w.adicCompletion E) Circle}
variable {m : ℕ} (τ : FDRep ℂ (Gn g (m + 1))) {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] (π : Representation ℂ (GL (Fin (m + 1)) (w.adicCompletion E)) V)
    (ρ₀ : Representation ℂ (GL (Fin m) (w.adicCompletion E)) V') (L : Module.Dual ℂ V) (l' : Module.Dual ℂ V')
    (φ : τ →ₗ[ℂ] V)
include hi

theorem DiscreteGroups.sglob.DzRed.FR_supp (hψ : ∀ x : ℤ_[g], ψ (i (x : ℚ_[g])) = ψ₀ (PadicInt.toZMod x)) (h0 : ψ₀ ≠ 1)
    (hτ : IsCusp τ.character)
    (hφ : ∀ (κ : GL (Fin (m + 1)) ℤ_[g]) (x : τ),
      φ (τ.ρ (red g (m + 1) κ) x) = π (Matrix.GeneralLinearGroup.map i.toRingHom (inc g (m + 1) κ)) (φ x))
    (hL : IsFunctional ψ π L) (hl' : IsFunctional ψ⁻¹ ρ₀ l') (v' : V') (x : τ) (h : GL (Fin m) (w.adicCompletion E))
    (hne : FR π ρ₀ L l' (φ x) v' h ≠ 0) :
    ∃ u ∈ unipB (w.adicCompletion E) (Fin m), ∃ k ∈ KO (w.adicCompletion E) (Fin m), h = u * k := by sorry
