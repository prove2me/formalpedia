-- Prove2me | solution 1 for MeasureTheory.debut_empty
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:23:26.708938+00:00
-- url     : https://prove2.me/submissions/32912db1-125a-49c7-9ef3-2f7f296bbe6e

import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001


/-
Copyright (c) 2025 Lorenzo Luccioli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Luccioli, Rémy Degenne
-/

open Filter
open scoped ENNReal NNReal Topology

open MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
theorem solution [Preorder ι] [InfSet ι] (n : ι) : debut (∅ : Set (ι × Ω)) n = fun _ ↦ ⊤ :=
  hittingAfter_empty n
