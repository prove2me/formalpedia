-- Prove2me | Theorems.hex_15.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Model_restrictSpread_eq_5a288a64feeb
-- name    : P2M_GroundTheory_Heights__Heights_Model_restrictSpread_eq_5a288a64feeb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:47.665842+00:00
-- url     : https://prove2.me/theorems/158a2064-1313-54b6-99f9-2164c69a9fd8
-- title:
--   P2 M Ground Theory Heights  Heights Model restrict Spread eq 5a288a64feeb: P2 M Ground Theory Heights  Heights Model restrict Spread eq 5a288a64feeb
-- statement:
--   The P2 M Ground Theory Heights  Heights Model restrict Spread eq 5a288a64feeb construction uses the P2 M Ground Theory Heights  Heights Model restrict Spread eq 5a288a64feeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadGlue.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadGlue.lean#L46-L55

import Mathlib
import Definitions.hex_e0.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadGlue
import Definitions.hex_25.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsIsoGlueTwo
import Definitions.hex_04.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PVectorBundleLocal
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Definitions.hex_b9.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueCoherence
import Definitions.hex_bf.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Model_restrictSpread_eq_5a288a64feeb {X : Scheme.{0}} (f : X ⟶ SpecZ) (R : Type) [CommRing R]
    (E : (baseChange f R).Modules) {V W : X.Opens} (h : V ≤ W) {E' : (W : Scheme.{0}).Modules}
    (α : (Scheme.Modules.pullback (baseChangeMap f R ∣_ W)).obj E' ≅
      (Scheme.Modules.pullback (baseChangeMap f R ⁻¹ᵁ W).ι).obj E) :
    restrictSpread f R E h α =
      (pullbackCompIso (morphismRestrict_homOfLE (baseChangeMap f R) V W h) (Iso.refl _)).symm ≪≫
        pullbackCompIso rfl α ≪≫
        (pullbackCompIso (Scheme.homOfLE_ι _ ((baseChangeMap f R).preimage_mono h)) (Iso.refl _)).symm := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«restrictSpread_eq» := P2M_GroundTheory_Heights__Heights_Model_restrictSpread_eq_5a288a64feeb
