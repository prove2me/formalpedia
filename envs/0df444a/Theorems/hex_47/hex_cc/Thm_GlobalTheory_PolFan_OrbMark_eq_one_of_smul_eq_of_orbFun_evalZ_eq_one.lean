-- Prove2me | Theorems.hex_47.hex_cc.Thm_GlobalTheory_PolFan_OrbMark_eq_one_of_smul_eq_of_orbFun_evalZ_eq_one
-- name    : GlobalTheory.PolFan.OrbMark.eq_one_of_smul_eq_of_orbFun_evalZ_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:13:44.019694+00:00
-- url     : https://prove2.me/theorems/47cc2cde-60b9-5d11-b001-83bdc007ed4a
-- title:
--   Orb Mark: eq one of smul eq of orb Fun eval Z eq one
-- statement:
--   The Orb Mark construction uses the eq one of smul eq of orb Fun eval Z eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MarkedOrbitFormPrimitive.lean#L14-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MarkedOrbitFormPrimitive.lean#L14-L69

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_ad.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemilinearPullbackOfMarkedOrbitIndicatorStatement
import Definitions.hex_21.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntBilinFormDescendAlongSurjectiveStatement
import Definitions.hex_7e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedOrbitFormPrimitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.OrbMark

theorem GlobalTheory.PolFan.OrbMark.eq_one_of_smul_eq_of_orbFun_evalZ_eq_one :
    ∀ {O : Type} [CommRing O] (bar : O → O) (w0 : O) {X₀ : Type} [AddCommGroup X₀] [Module O X₀]
      (v : LinearMap.BilinForm ℤ X₀) (hv : v ∈ balForms bar X₀), IsPrim bar (⟨v, hv⟩ : balForms bar X₀) →
      ∀ {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X] (β : LinearMap.BilinForm ℤ X),
        (OrbMark.orbFun O w0 v).evalZ β = 1 →
        ∀ (k : ℕ) (β' : LinearMap.BilinForm ℤ X), (k : ℤ) • β' = β → k = 1 := by sorry
