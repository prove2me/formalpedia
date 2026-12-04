-- Prove2me | Theorems.hex_20.hex_2a.Thm_GlobalTheory_BKReal_unitPowMap_gal
-- name    : GlobalTheory.BKReal.unitPowMap_gal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:55:38.032387+00:00
-- url     : https://prove2.me/theorems/202a920d-3eb3-524d-a8a9-710d2189bdaa
-- title:
--   BKReal: unit Pow Map gal
-- statement:
--   The BKReal construction uses the unit Pow Map gal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/RealisesUnitPow.lean#L115-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/RealisesUnitPow.lean#L115-L120

import Mathlib
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_26.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RealisesUnitPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.Prism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.BKReal.unitPowMap_gal (F : FinExt l) {T J : Type} [AddCommGroup T] [Module ℤ_[l] T] [Fintype J]
    [DecidableEq J] (β : Module.Basis J ℤ_[l] T) (g : GQ l) (ρ : T →ₗ[ℤ_[l]] T) (hρ : ∀ x, ρ x = x)
    (x : J → Ainf l) : unitPowMap F β (fun i => Per.σA g (x i)) =
      TensorProduct.map (galW l g).toLinearMap ρ (unitPowMap F β x) := by sorry
