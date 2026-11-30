-- Prove2me | Theorems.hex_04.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_unit_res_66c9ddc68c1b
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_unit_res_66c9ddc68c1b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:43:20.057966+00:00
-- url     : https://prove2.me/theorems/04cc3652-8d35-54e0-99df-632ad90c2eb6
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Flag Restrict unit res 66c9ddc68c1b: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers D
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Flag Restrict unit res 66c9ddc68c1b construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Flag Restrict unit res 66c9ddc68c1b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFullFlagRestrictBundle.lean#L70-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFullFlagRestrictBundle.lean#L70-L84

import Mathlib
import Definitions.hex_d1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictFibre
import Definitions.hex_b8.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V] {B : ChartBundle O (mseg x) N V}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_unit_res_66c9ddc68c1b (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {s : ∀ k, ι k} (hs : mseg (genPt (kap O) Q) s ≠ 0) {f w : Ω}
    (hf : f ∈ chartRing O (mseg x) s) (hf0 : rs x Q f ≠ 0) (hw : IsUnitOn O (mseg x) s f w) :
    w ∈ locAlg x Q ∧ w⁻¹ ∈ locAlg x Q ∧ rs x Q w ≠ 0 ∧
      IsUnitOn (kap O) (mseg (genPt (kap O) Q)) s (rs x Q f) (rs x Q w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«NumbersDVR».«Bundles».«FlagRestrict».«unit_res» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_unit_res_66c9ddc68c1b
