-- Prove2me | Theorems.hex_19.hex_d0.Thm_P2M_Formalism_RepresentationBoundsCohomology_ringDataObjects_eDiag__ad50552d9a48
-- name    : P2M_Formalism_RepresentationBoundsCohomology_ringDataObjects_eDiag__ad50552d9a48
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:27:40.370807+00:00
-- url     : https://prove2.me/theorems/19d013c9-56f0-4889-bdf3-b07660c0cca6
-- title:
--   P2 M Formalism Representation Bounds Cohomology ring Data Objects e Diag  ad50552d9a48: P2 M Formalism Representation Bounds Cohomology ring Data Objects e Diag  ad50552d9a48
-- statement:
--   The P2 M Formalism Representation Bounds Cohomology ring Data Objects e Diag  ad50552d9a48 construction uses the P2 M Formalism Representation Bounds Cohomology ring Data Objects e Diag  ad50552d9a48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/RingObjectsOfMatrixData.lean#L50-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/RingObjectsOfMatrixData.lean#L50-L106

import Definitions.hex_65.hex_f7.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_FinrankRangeEq
import Definitions.hex_02.hex_7d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_RingObjectsOfMatrixData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities

theorem P2M_Formalism_RepresentationBoundsCohomology_ringDataObjects_eDiag__ad50552d9a48 (A : Type) [CommRing A] (d : Type) [Fintype d] [DecidableEq d] (S : d → Prop)
    [DecidablePred S] (β : d → A) (t : ℕ) (α : ℕ → A) :
    (Matrix.diagonal fun a => if S a then (1 : A) else 0) * ((List.range t).tail.map fun i =>
      (Matrix.diagonal fun a => if S a then β a else 0) -
        α i • (Matrix.diagonal fun a => if S a then (1 : A) else 0)).prod =
      Matrix.diagonal fun a => if S a then ∏ i ∈ Finset.Ioo 0 t, (β a - α i) else 0 := by sorry

alias «Formalism».«RepresentationBoundsCohomology».«ringDataObjects».«eDiag'» := P2M_Formalism_RepresentationBoundsCohomology_ringDataObjects_eDiag__ad50552d9a48
