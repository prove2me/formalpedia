-- Prove2me | Theorems.hex_2f.hex_2e.Thm_DiscreteGroups_sglob_DzRed_exists_lift_unipB
-- name    : DiscreteGroups.sglob.DzRed.exists_lift_unipB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:03:10.031879+00:00
-- url     : https://prove2.me/theorems/2f2e6597-b4f1-559c-b290-e076e8dbd757
-- title:
--   Dz Red: exists lift unip B
-- statement:
--   The Dz Red construction uses the exists lift unip B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedLift.lean#L31-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedLift.lean#L31-L62

import Mathlib
import Definitions.hex_2c.hex_2e.Def_Development_DiscreteGroups_GlobalIrreducibility_SuppConst
import Definitions.hex_6d.hex_5f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedMat
import Definitions.hex_66.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedLift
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

theorem DiscreteGroups.sglob.DzRed.exists_lift_unipB (hψ : ∀ x : ℤ_[g], ψ (i (x : ℚ_[g])) = ψ₀ (PadicInt.toZMod x)) {n : ℕ}
    {u : Gn g n} (hu : u ∈ unipB (ZMod g) (Fin n)) :
    ∃ κ : GL (Fin n) ℤ_[g], red g n κ = u ∧
      Matrix.GeneralLinearGroup.map i.toRingHom (inc g n κ) ∈ unipB (w.adicCompletion E) (Fin n) ∧
      ψ (superDiag (Matrix.GeneralLinearGroup.map i.toRingHom (inc g n κ))) = ψ₀ (superDiag u) := by sorry
