-- Prove2me | solution 1 for MeasureTheory.ProgMeasurableSet.measurableSet_preimage_prodMk
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:23:13.86117+00:00
-- url     : https://prove2.me/submissions/50eb4ce3-9a33-4193-852a-b7887685dcec

import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Theorems.hex_5f.hex_1c.Thm_MeasureTheory_ProgMeasurableSet_measurableSet_prod


/-
Copyright (c) 2025 Lorenzo Luccioli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Luccioli, Rémy Degenne
-/

open Filter
open scoped ENNReal NNReal Topology

open MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
theorem solution [Preorder ι] [MeasurableSpace ι]
    {𝓕 : Filtration ι mΩ} {E : Set (ι × Ω)} (hE : ProgMeasurableSet E 𝓕) (t : ι) :
    MeasurableSet[𝓕 t] {ω | (t, ω) ∈ E} :=
  (hE.measurableSet_prod t).preimage
    (@measurable_prodMk_left _ _ _ (𝓕 t) (⟨t, le_rfl⟩ : Set.Iic t))
