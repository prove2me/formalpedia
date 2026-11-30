-- Prove2me | Theorems.hex_0f.hex_f5.Thm_Auto_aux_rv_eLpNorm_complexTwistedAverageAtScale_sub_le_sum
-- name    : Auto.aux_rv_eLpNorm_complexTwistedAverageAtScale_sub_le_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:21.461142+00:00
-- url     : https://prove2.me/theorems/0ff51f38-7cc6-485e-9b5e-8a79e9411cdd
-- title:
--   Auto: aux rv e Lp Norm complex Twisted Average At Scale sub le sum
-- statement:
--   The Auto construction uses the aux rv e Lp Norm complex Twisted Average At Scale sub le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4239-L4297
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4239-L4297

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

theorem Auto.aux_rv_eLpNorm_complexTwistedAverageAtScale_sub_le_sum {n : ℕ}
    (a b : ℝ) (χ : ℝ → ℝ) (f : Fin n → rteRealVector n → ℂ)
    (hint : ∀ ε : Fin n → Fin 2, ∀ x : rteRealVector n, ∀ r : Fin 2,
      Integrable (fun s : ℝ ↦
        (scaleKernel (if r = 0 then a else b) χ s : ℂ) * ∏ i,
          (complexComponent ε f i (x + s • coordinateAxis i) : ℂ)))
    (hmem : ∀ ε : Fin n → Fin 2,
      MemLp (fun x ↦ Auto.rteTwistedAverageAtScale a χ
          (complexComponent ε f) x -
        Auto.rteTwistedAverageAtScale b χ (complexComponent ε f) x) 2 volume) :
    eLpNorm (fun x ↦ complexTwistedAverageAtScale a χ f x -
      complexTwistedAverageAtScale b χ f x) 2 volume ≤
      ∑ ε : Fin n → Fin 2, eLpNorm
        (fun x ↦ Auto.rteTwistedAverageAtScale a χ
            (complexComponent ε f) x -
          Auto.rteTwistedAverageAtScale b χ
            (complexComponent ε f) x) 2 volume := by sorry
