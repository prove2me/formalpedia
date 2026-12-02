-- Prove2me | Theorems.hex_07.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_hPlus_conj_eab051a74468
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_hPlus_conj_eab051a74468
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:46.91318+00:00
-- url     : https://prove2.me/theorems/075c80ac-dd5c-5072-a2bf-5b1aa1f5ad76
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close h Plus conj eab051a74468: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close h Plus conj eab051a74468
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close h Plus conj eab051a74468 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close h Plus conj eab051a74468 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/EvalConeConj.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/EvalConeConj.lean#L34-L44

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_ad.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_EvalConeConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_hPlus_conj_eab051a74468 {P : ArithVariety n} {D : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData P} (G : ChartForms D) (Γ : GenSystem P)
    (N : HermLine n) (hN : N.ConjInvariant) (w : Cone D.dims ℂ) (hw : BlockNonzero w) :
    hPlus G Γ N (fun o i ↦ starRingEnd ℂ (w o i)) = hPlus G Γ N w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«hPlus_conj» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_hPlus_conj_eab051a74468
