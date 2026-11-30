-- Prove2me | solution 1 for IsCaglad.tendsto_nhdsGT_rightLim
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:17:20.461211+00:00
-- url     : https://prove2.me/submissions/92ab3d0e-af01-41e7-8f6e-83af59251185

import Definitions.hex_3c.hex_c8.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Cadlag_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Nick Kuhn, Yongxi Lin, Rohit Manokaran, Etienne Marion, Kexing Ying
-/

/-! # Càdlàg functions

This file defines *càdlàg functions*, i.e. right-continuous functions with left limits. These
are for instance a common hypothesis made on stochastic processes.

Using the `to_dual` machinery we also define *càglàd functions* (left-continuous with right limits).

-/


open Filter TopologicalSpace Bornology
open scoped Topology ENNReal

to_dual_name_hint Right Left, Cadlag Caglad

variable {X Y : Type*} [TopologicalSpace X] {f g : X → Y}

section Basic

variable [Preorder X] [TopologicalSpace Y]

/- TODO: Cannot tag this with `fun_prop` because it fails when tagging a lemma
because of `to_dual`. -/

end Basic



variable [LinearOrder X] [TopologicalSpace Y]

theorem solution [OrderTopology X] (hf : IsCaglad f) (x : X) :
    Tendsto f (𝓝[>] x) (𝓝 (f.rightLim x)) :=
  tendsto_rightLim_of_tendsto (hf.tendsto_nhdsGT x)
