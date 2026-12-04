-- Prove2me | Theorems.hex_33.hex_0f.Thm_GlobalTheory_CovGrp_coord_span_zero
-- name    : GlobalTheory.CovGrp.coord_span_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:20:19.793294+00:00
-- url     : https://prove2.me/theorems/330fc171-47ee-5ff4-bbc8-eb1ac49f5ab0
-- title:
--   Cov Grp: coord span zero
-- statement:
--   The Cov Grp construction uses the coord span zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealIntegralUnipotentBesselModelsCountableSubgro.lean#L16-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealIntegralUnipotentBesselModelsCountableSubgro.lean#L16-L43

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

theorem GlobalTheory.CovGrp.coord_span_zero (Q : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ) (Qi : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ)
    (hQ1 : Qi * Q = 1) (lam : ℂ) (e : Fin r → Fin n → ℂ)
    (he : ∀ a : Fin r, Q *ᵥ Pi.single (eI k r a) 1 = lam ^ (r - (a : ℕ)) • e a)
    (c : ℕ) (y : Fin n → ℂ) (hy : y ∈ Formalism.L2.SG.HidaSetting.spanLt e c) (i : Fin (2 * r + k + 1)) (hi : c ≤ i.val) :
    (Qi *ᵥ y) i = 0 := by sorry
