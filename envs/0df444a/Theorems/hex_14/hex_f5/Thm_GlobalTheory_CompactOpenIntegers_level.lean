-- Prove2me | Theorems.hex_14.hex_f5.Thm_GlobalTheory_CompactOpenIntegers_level
-- name    : GlobalTheory.CompactOpenIntegers.level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T02:24:33.653519+00:00
-- url     : https://prove2.me/theorems/14f52be3-3021-5420-9685-c4a247d3db68
-- title:
--   Compact Open Integers: level
-- statement:
--   The Compact Open Integers construction uses the level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L312-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L312-L355

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceAdeleRingNumberField
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_ee.hex_ac.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_sf
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_Mem_Col2_LevOk_level
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenIntegers
variable {S : Type} [CommRing S] {n : Type} [Fintype n] [DecidableEq n]
variable [TopologicalSpace S] [IsTopologicalRing S] {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.CompactOpenIntegers.level [T2Space S] {φ : G →* GL n S} (hφ : IsClosedEmbedding φ) {e f g : S}
    (he : e * e = e) (hf : f * f = f) (hg : g * g = g) (hef : e * f = 0) (heg : e * g = 0) (hfg : f * g = 0)
    (se : ∀ x, ∃ x', φ x' = Units.map (cutHom he) (φ x)) (sf : ∀ x, ∃ x', φ x' = Units.map (cutHom hf) (φ x))
    (sg : ∀ x, ∃ x', φ x' = Units.map (cutHom hg) (φ x))
    {Λ : Set (n → S)} (hΛ : IsCompact Λ) (ho : IsOpen {y : n → S | e • y ∈ Λ}) (hs : ∀ y ∈ Λ, e • y = y)
    (hy : ∀ j, e • Pi.single j (1 : S) ∈ Submodule.span S Λ) {Γ P Q R J L : Subgroup G} (hΓ : Γ.Normal)
    (iΓ : ∀ x, x ∈ Γ ↔ cut (e + f + g) (φ x).val = (φ x).val)
    (iP : ∀ x, x ∈ P ↔ cut e (φ x).val = (φ x).val) (iQ : ∀ x, x ∈ Q ↔ cut f (φ x).val = (φ x).val)
    (iR : ∀ x, x ∈ R ↔ cut g (φ x).val = (φ x).val)
    (lJ : J ≤ Q) (cJ : IsCompact (J : Set G)) (oJ : IsOpen (J.subgroupOf Q : Set Q))
    (lL : L ≤ R) (cL : IsCompact (L : Set G)) (oL : IsOpen (L.subgroupOf R : Set R)) (b : G) :
    ∃ M ≤ Γ, IsCompact (M : Set G) ∧ IsOpen (M.subgroupOf Γ : Set Γ) ∧
      ∀ k, k ∈ M ↔ ∃ κ x y, (κ ∈ P ∧ ∀ y : n → S, e • y = y → (y ∈ Λ ↔ (φ κ).val *ᵥ y ∈ Λ)) ∧
        x ∈ J ∧ y ∈ L ∧ k = b⁻¹ * (κ * x * y) * b := by sorry
