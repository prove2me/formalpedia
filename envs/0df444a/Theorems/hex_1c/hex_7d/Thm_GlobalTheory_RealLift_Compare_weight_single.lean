-- Prove2me | Theorems.hex_1c.hex_7d.Thm_GlobalTheory_RealLift_Compare_weight_single
-- name    : GlobalTheory.RealLift.Compare.weight_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:06:39.233345+00:00
-- url     : https://prove2.me/theorems/1c7d2c65-9638-5881-aa22-b4a4d51637ed
-- title:
--   Compare: weight single
-- statement:
--   The Compare construction uses the weight single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousDblIncl.lean#L166-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousDblIncl.lean#L166-L178

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousDblIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.Compare
variable {F : Type} [Field F] [NumberField F]
variable (hvac : ∀ (p q r s : ℕ) (D : Ix r s → ℂ), fockAct2 p q r s (Matrix.diagonal D) (1 : Formalism.BasicNotions.TH.Pol p q r s) =
    ((((p : ℂ) - q) / 2) * ∑ c, D c * Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) c) • (1 : Formalism.BasicNotions.TH.Pol p q r s))
include hvac

theorem GlobalTheory.RealLift.Compare.weight_single (P Q R S : ℕ) (c : InfinitePlace F → ℂ) (w₀ w : InfinitePlace F) :
    (fockAct2 P Q R S (if w = w₀ then Complex.I • (1 : Mat R S) else 0) +
      (c w * (if w = w₀ then Complex.I • (1 : Mat R S) else 0).trace) • 1) (1 : Formalism.BasicNotions.TH.Pol P Q R S) =
    (if w = w₀ then (((P : ℂ) - Q) / 2) * (Complex.I * R - Complex.I * S) + c w₀ * (Complex.I * ((R : ℂ) + S)) else 0) •
      (1 : Formalism.BasicNotions.TH.Pol P Q R S) := by sorry
