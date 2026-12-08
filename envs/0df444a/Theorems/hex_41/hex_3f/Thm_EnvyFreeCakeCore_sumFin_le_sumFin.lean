-- Prove2me | Theorems.hex_41.hex_3f.Thm_EnvyFreeCakeCore_sumFin_le_sumFin
-- name    : EnvyFreeCakeCore.sumFin_le_sumFin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T09:07:07.473541+00:00
-- url     : https://prove2.me/theorems/413ff0f6-0216-5e00-8379-dd0207a5581a
-- title:
--   Sum Fin le sum Fin: ! ## Section 4: Universal Envy-Free Implies Proportionality over Arbitrary n Agents
-- statement:
--   ! ## Section 4: Universal Envy-Free Implies Proportionality over Arbitrary n Agents
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EnvyFreeCakeCore.sumFin_le_sumFin` from `lean/EnvyFreeCakeCore.lean` (`ARR-2026-1MTAKEP0F086AS8D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Envy-Free Cake-Cutting for Five Agents", AIRR.SCIENCE record ARR-2026-1MTAKEP0F086AS8D, https://airr.science/papers/ARR-2026-1MTAKEP0F086AS8D/ (DOI: 10.5281/zenodo.24651619) â€” lean/EnvyFreeCakeCore.lean#L82-L90

import Definitions.hex_22.hex_87.Def_EnvyFreeCakeCore_86AS8D

open EnvyFreeCakeCore

theorem EnvyFreeCakeCore.sumFin_le_sumFin {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by sorry
