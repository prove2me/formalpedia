-- Prove2me | Theorems.hex_2d.hex_35.Thm_Formalism_MainNotions_flipOneThree_Pf_wit_of_factors
-- name    : Formalism.MainNotions.flipOneThree.Pf.wit_of_factors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:04:41.725671+00:00
-- url     : https://prove2.me/theorems/2d35f530-1533-5823-8e0c-2e1d4f203e2b
-- title:
--   Pf: wit of factors
-- statement:
--   The Pf construction uses the wit of factors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorsLEOfFintype.lean#L111-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorsLEOfFintype.lean#L111-L123

import Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
import Definitions.hex_76.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NLeDAll
import Definitions.hex_c8.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoSumBoundOfMapsSplitting
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Definitions.hex_f0.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfFintype
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)

theorem Formalism.MainNotions.flipOneThree.Pf.wit_of_factors {A : Submodule R.O (Vsp R.Kf lam0)} {A' : Submodule R.O (Module.Dual R.Kf (Vsp R.Kf lam0))}
    {n : ℕ} {D : ℝ} (hD : 0 ≤ D) (h : FactorsLE p (be (Kf := R.Kf) p 1 lam0) A A' n D) :
    ∃ (x : Fin n → Vsp R.Kf lam0) (y : Fin n → Module.Dual R.Kf (Vsp R.Kf lam0)) (z : R.O),
      (∀ i, x i ∈ A) ∧ (∀ i, y i ∈ A') ∧ z ≠ 0 ∧ vLEO p z D ∧
      ∀ i j, be p 1 lam0 (x i) (y j) = if i = j then algebraMap R.O R.Kf z else 0 := by sorry
