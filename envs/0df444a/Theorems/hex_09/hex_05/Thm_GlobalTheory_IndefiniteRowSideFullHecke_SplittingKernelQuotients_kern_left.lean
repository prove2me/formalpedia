-- Prove2me | Theorems.hex_09.hex_05.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplittingKernelQuotients_kern_left
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.kern_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:39:50.282281+00:00
-- url     : https://prove2.me/theorems/0905c9fe-7e41-54cf-aa75-0638398ce1cc
-- title:
--   Splitting Kernel Quotients: kern left
-- statement:
--   The Splitting Kernel Quotients construction uses the kern left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/OmegaUpDownForms.lean#L172-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/OmegaUpDownForms.lean#L172-L175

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.kern_left (hw : IsWeil ψ χA χB om) (f : Theta ψ A B) {γ : GA D A} (hγ : γ ∈ GQ A) {δ : GA D B} (hδ : δ ∈ GQ B)
    (g : GA D A) (h : GA D B) : kern om f (γ * g) (δ * h) = kern om f g h := by sorry
