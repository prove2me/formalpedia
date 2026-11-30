-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.FC.prim_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:14:09.63297+00:00
-- url     : https://prove2.me/submissions/a25b7f09-0dfc-4bdd-b85d-616c621723f0

import Mathlib
import Definitions.hex_c6.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFC
import Definitions.hex_22.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_IndepOf
import Theorems.hex_a1.hex_23.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_prim_of
import Theorems.hex_c0.hex_c6.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_indep_of
import Theorems.hex_45.hex_02.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_sat_of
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
namespace PI.UnitaryGroupMassFormula.CntFormula.FC
theorem _root_.solution (hR : RedData ϖ k r n b Λ) (H : Loc.HermSp M V) (hϖ : Irreducible ϖ)
    (o2 : ∀ x : E, ∃ c : 𝒪[F], c ≠ 0 ∧ algebraMap F E c * x ∈ M.L.O)
    (o3 : ∀ x ∈ M.L.O, x ≠ 0 → ∃ j : ℕ, ∃ u ∈ M.L.O, (∃ w ∈ M.L.O, u * w = 1) ∧
      x = algebraMap F E ϖ ^ j * u)
    {ι : Type} [Fintype ι] (v : ι → V) (hv : ∀ a, v a ∈ Λ) :
    H.Prim Λ v ↔ LinearIndependent k (fun a => red hR (v a)) :=
  ⟨prim_of hR H hϖ v hv, fun hX => ⟨hv, indep_of hR hϖ o2 o3 v hv hX, sat_of hR hϖ o2 o3 v hv hX⟩⟩
end PI.UnitaryGroupMassFormula.CntFormula.FC
