-- Prove2me | Theorems.hex_35.hex_04.Thm_DiscreteGroups_sglob_DzRed_phi_apply
-- name    : DiscreteGroups.sglob.DzRed.phi_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:49:34.918632+00:00
-- url     : https://prove2.me/theorems/350494d0-c304-57f8-891d-1ce301fe6abf
-- title:
--   Dz Red: phi apply
-- statement:
--   The Dz Red construction uses the phi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedInt.lean#L149-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedInt.lean#L149-L150

import Mathlib
import Definitions.hex_3c.hex_81.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoKO
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_16.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedInt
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
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocLanglands
open scoped Pointwise
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
local notation "NK₁[" k ", " m "]" =>
  ((unipB k (Fin m) : Set (GL (Fin m) k)) * (KOne k (Fin m) : Set (GL (Fin m) k)))
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
variable (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)

theorem DiscreteGroups.sglob.DzRed.phi_apply {m : ℕ} (b : GL (Fin m) ℤ_[g]) :
    phi i m b = Matrix.GeneralLinearGroup.map i.toRingHom (inc g m b) := by sorry
