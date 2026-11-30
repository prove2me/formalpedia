-- Prove2me | Theorems.hex_45.hex_02.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_sat_of
-- name    : PI.UnitaryGroupMassFormula.CntFormula.FC.sat_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:53:21.209132+00:00
-- url     : https://prove2.me/theorems/45023b07-d2b4-5410-82bf-b4ccee79da3c
-- title:
--   FC: sat of
-- statement:
--   The FC construction uses the sat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/IndepOf.lean#L102-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/IndepOf.lean#L102-L194

import Mathlib
import Definitions.hex_c6.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFC
import Definitions.hex_22.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_IndepOf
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel
open Classical
open PI.UnitaryGroupMassFormula.CntFormula.FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]
variable {ϖ : 𝒪[F]} {k : Type} [Field k] {r : M.L.O →+* k} {n : ℕ} {b : Fin n → V}
  {Λ : Submodule M.L.O V}

theorem PI.UnitaryGroupMassFormula.CntFormula.FC.sat_of (hR : RedData ϖ k r n b Λ) (hϖ : Irreducible ϖ)
    (o2 : ∀ x : E, ∃ c : 𝒪[F], c ≠ 0 ∧ algebraMap F E c * x ∈ M.L.O)
    (o3 : ∀ x ∈ M.L.O, x ≠ 0 → ∃ j : ℕ, ∃ u ∈ M.L.O, (∃ w ∈ M.L.O, u * w = 1) ∧
      x = algebraMap F E ϖ ^ j * u)
    {ι : Type} [Fintype ι] (v : ι → V) (hv : ∀ a, v a ∈ Λ)
    (hX : LinearIndependent k (fun a => red hR (v a))) :
    ∀ x ∈ Λ, x ∈ Submodule.span E (Set.range v) → x ∈ Submodule.span M.L.O (Set.range v) := by sorry
