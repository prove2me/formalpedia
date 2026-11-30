-- Prove2me | Theorems.hex_3e.hex_39.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_genPt_ne_zero_of_mseg_4e081d412e47
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_genPt_ne_zero_of_mseg_4e081d412e47
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:33:53.753423+00:00
-- url     : https://prove2.me/theorems/3e39dac6-dd09-4991-86f4-b9fe789c1442
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Flag Restrict gen Pt ne zero of mseg 4e081d412e47: P2 M Ground Theory Heights  Heights Indefinite Row Side Full H
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Flag Restrict gen Pt ne zero of mseg 4e081d412e47 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Flag Restrict gen Pt ne zero of mseg 4e081d412e47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFullFlagRestrictLoc.lean#L371-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFullFlagRestrictLoc.lean#L371-L373

import Mathlib
import Definitions.hex_72.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsLocFrac
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_genPt_ne_zero_of_mseg_4e081d412e47 {s : ∀ k, ι k} (hs : mseg (genPt (kap O) Q) s ≠ 0) (k : K) :
    genPt (kap O) Q ⟨k, s k⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«NumbersDVR».«Bundles».«FlagRestrict».«genPt_ne_zero_of_mseg» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_genPt_ne_zero_of_mseg_4e081d412e47
