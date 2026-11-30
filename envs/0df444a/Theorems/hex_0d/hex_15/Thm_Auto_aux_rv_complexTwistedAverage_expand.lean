-- Prove2me | Theorems.hex_0d.hex_15.Thm_Auto_aux_rv_complexTwistedAverage_expand
-- name    : Auto.aux_rv_complexTwistedAverage_expand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:36.323469+00:00
-- url     : https://prove2.me/theorems/0d15e3ba-f670-5dd4-a946-ac33f9568712
-- title:
--   Auto: aux rv complex Twisted Average expand
-- statement:
--   The Auto construction uses the aux rv complex Twisted Average expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4156-L4205
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4156-L4205

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_rv_complexTwistedAverage_expand {n : ℕ} (χ : ℝ → ℝ)
    (f : Fin n → rteRealVector n → ℂ) (x : rteRealVector n)
    (hint : ∀ ε : Fin n → Fin 2, Integrable (fun s : ℝ ↦
      (χ s : ℂ) * ∏ i, (complexComponent ε f i (x + s • coordinateAxis i) : ℂ))) :
    complexTwistedAverage χ f x =
      ∑ ε : Fin n → Fin 2, aux_rv_complexComponentPhase ε *
        (Auto.rteTwistedAverage χ (complexComponent ε f) x : ℂ) := by sorry
