-- Prove2me | Theorems.hex_0e.hex_1c.Thm_GroundTheory_PAdicHodge_PhiModule_nonempty_slopeFiltration_of
-- name    : GroundTheory.PAdicHodge.PhiModule.nonempty_slopeFiltration_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:58:12.386493+00:00
-- url     : https://prove2.me/theorems/0e1c6b4d-42d8-56f2-aa01-6e77bf2bc748
-- title:
--   Phi Module: nonempty slope Filtration of
-- statement:
--   The Phi Module construction uses the nonempty slope Filtration of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFiltration.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFiltration.lean#L107-L112

import Mathlib
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Definitions.hex_0c.hex_0a.Def_GroundTheory_PAdicHodge_SlopeFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Module
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
universe u
variable {F : FrobeniusLift K}
variable {M : Type u} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]

theorem GroundTheory.PAdicHodge.PhiModule.nonempty_slopeFiltration_of {Φ : M →ₛₗ[F.phi] M}
    (hss : ∀ (M' : Type u) [AddCommGroup M'] [Module (Robba K) M'] [Module.Free (Robba K) M']
      [Module.Finite (Robba K) M'] (Φ' : M' →ₛₗ[F.phi] M'), IsSemistable F Φ' →
      0 < finrank (Robba K) M' → IsPure F Φ' ((deg F.unitOrd Φ' : ℚ) / finrank (Robba K) M'))
    (hHN : Nonempty (HNFiltration F Φ)) : Nonempty (SlopeFiltration F Φ) := by sorry
