-- Prove2me | Theorems.hex_27.hex_de.Thm_GlobalTheory_CovGrp_mem_nset
-- name    : GlobalTheory.CovGrp.mem_nset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:20:25.815487+00:00
-- url     : https://prove2.me/theorems/27dee7fc-01d6-59dd-a514-2f0f0a955a12
-- title:
--   Cov Grp: mem nset
-- statement:
--   The Cov Grp construction uses the mem nset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealIntegralUnipotentBesselModelsCountableSubgro.lean#L45-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealIntegralUnipotentBesselModelsCountableSubgro.lean#L45-L106

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealIntegralUnipotentBesselModelsCountableSubgro
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovGrp
open Formalism.QuantumDeterminants Formalism.L2.SG.PoincareInHH.PoincareSetting
variable {n k r : ℕ}

theorem GlobalTheory.CovGrp.mem_nset (J : Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ)
    (Qi : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ) (hQ1 : Qi * Q = 1) (hQ2 : Q * Qi = 1)
    (hH : Qᴴ * J * Q = Hpk k r) (lam : ℂ) (e : Fin r → Fin n → ℂ)
    (he : ∀ a : Fin r, Q *ᵥ Pi.single (eI k r a) 1 = lam ^ (r - (a : ℕ)) • e a)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : Mᴴ * J * M = J)
    (hS : ∀ a : Fin r, (M - 1) *ᵥ e a ∈ Formalism.L2.SG.HidaSetting.spanLt e a.1)
    (hX : ∀ y, (∀ a, star (e a) ⬝ᵥ (J *ᵥ y) = 0) → (M - 1) *ᵥ y ∈ Formalism.L2.SG.HidaSetting.spanLt e r) :
    Qi * M * Q ∈ Nset k r := by sorry
