-- Prove2me | Theorems.hex_05.hex_26.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplittingKernelQuotients_kern_right
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.kern_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:08:07.760067+00:00
-- url     : https://prove2.me/theorems/0526f43f-392c-53de-b2d9-16e2583ca5b5
-- title:
--   Splitting Kernel Quotients: kern right
-- statement:
--   The Splitting Kernel Quotients construction uses the kern right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/OmegaUpDownForms.lean#L167-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/OmegaUpDownForms.lean#L167-L170

import Mathlib
import Definitions.hex_29.hex_a1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WeilIdempotents
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OmegaUpDownForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {A B : HSp D} {χA χB : (AE D)ˣ →* Circle} {om : Rep ψ A B}

theorem GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.kern_right (f : Theta ψ A B) (g g' : GA D A) (h h' : GA D B) :
    kern om f (g * g') (h * h') = kern om (om (g', h') f) g h := by sorry
