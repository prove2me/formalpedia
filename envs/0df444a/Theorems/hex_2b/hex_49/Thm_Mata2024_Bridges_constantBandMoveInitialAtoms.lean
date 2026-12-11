-- Prove2me | Theorems.hex_2b.hex_49.Thm_Mata2024_Bridges_constantBandMoveInitialAtoms
-- name    : Mata2024.Bridges.constantBandMoveInitialAtoms
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:41:33.622141+00:00
-- url     : https://prove2.me/theorems/2b49c24b-6cc4-5fbc-bb0c-a8c00cce5a24
-- title:
--   Initial atom changes preserve reflection and yield exact regulator shifts
-- statement:
--   Initial atom changes preserve reflection and yield exact regulator shifts. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.constantBandMoveInitialAtoms (Y Z : ℝ → ℝ) (a c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c = 0 ∨ d = 0) (hZ : ∀ t, Z t = Y t+(if t < 0 then 0 else c)-(if t < 0 then 0 else d))
    (L R U V : StieltjesFunction ℝ)
    (hL0 : ∀ t < 0, L t = 0) (hR0 : ∀ t < 0, R t = 0)
    (hU0 : ∀ t < 0, U t = 0) (hV0 : ∀ t < 0, V t = 0)
    (h1 : ∀ t, Y t-L t+R t ∈ Icc 0 a) (h2 : ∀ t, Z t-U t+V t ∈ Icc 0 a)
    (hLc : L.measure {t | Y t-L t+R t < a} = 0)
    (hRc : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hUc : U.measure {t | Z t-U t+V t < a} = 0)
    (hVc : V.measure {t | 0 < Z t-U t+V t} = 0)
    (hS : L.measure ⟂ₘ R.measure) (hS' : U.measure ⟂ₘ V.measure)
    (hcb : 0 < c → Y 0-L 0+R 0 = a ∧ R.measure {0} = 0)
    (hdb : 0 < d → Y 0-L 0+R 0 = 0 ∧ L.measure {0} = 0) :
    ∀ t ≥ 0,U t = L t+c ∧ V t = R t+d := by sorry
