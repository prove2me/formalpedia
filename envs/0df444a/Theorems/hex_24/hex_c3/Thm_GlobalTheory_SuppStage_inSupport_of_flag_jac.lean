-- Prove2me | Theorems.hex_24.hex_c3.Thm_GlobalTheory_SuppStage_inSupport_of_flag_jac
-- name    : GlobalTheory.SuppStage.inSupport_of_flag_jac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:21:19.751674+00:00
-- url     : https://prove2.me/theorems/24c3f56f-cdbf-5bb9-b6b2-4e53a7a1d29b
-- title:
--   Supp Stage: in Support of flag jac
-- statement:
--   The Supp Stage construction uses the in Support of flag jac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharInCuspidalSupportOfJacquetSubquotientFactor.lean#L298-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharInCuspidalSupportOfJacquetSubquotientFactor.lean#L298-L408

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_53.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInSupportOfMultiProd
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ab.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharInCuspidalSupportOfJacquetSubquotientFactor
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.SuppStage
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β n V : Type} {c : β → Type} [Fintype β] [LinearOrder β] [∀ a, Fintype (c a)]
  [∀ a, DecidableEq (c a)] [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.SuppStage.inSupport_of_flag_jac (π : Representation ℂ (GL n k) V) (f : (Σ j, c j) ≃ n) (j₀ : β) {s : ℕ}
    {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ c j₀) (a : Fin s) (ha : d a = 1) (ψ : kˣ →* ℂˣ)
    (h : Flag (jac f π) {g | g j₀ ∈ Set.range (leviEmb k e)}
      (MonoidHom.mulSingle (fun j => GL (c j) k) j₀ '' unipRad k e)
      (fun z => Pi.mulSingle j₀ (blockScalar e a z))
      fun z => (absPow k ((modExp (fun a => Fin (d a)) a : ℂ) / 2) z : ℂ) * ψ z) : InSupport π ψ := by sorry
