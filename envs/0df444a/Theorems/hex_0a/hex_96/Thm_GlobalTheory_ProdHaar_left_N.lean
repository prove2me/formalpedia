-- Prove2me | Theorems.hex_0a.hex_96.Thm_GlobalTheory_ProdHaar_left_N
-- name    : GlobalTheory.ProdHaar.left_N
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:23:56.158126+00:00
-- url     : https://prove2.me/theorems/0a9631dd-9d17-56f9-a94a-1311b8ce06e6
-- title:
--   Prod Haar: left N
-- statement:
--   The Prod Haar construction uses the left N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSubgroupProductMeasureIsHaar.lean#L97-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSubgroupProductMeasureIsHaar.lean#L97-L112

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqSmulOfTwoSided
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupProductMeasureIsHaar
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.ProdHaar
open PI
variable {m : ℕ}

theorem GlobalTheory.ProdHaar.left_N (μ ν : Measure (MtM m)) [SFinite ν] {a : Matrix (Fin m) (Fin m) ℂ}
    (ha : ∀ᵐ h ∂μ, ∃ b : Matrix (Fin m) (Fin m) ℂ, a * Matrix.of h = Matrix.of h * b ∧
      ν.map (lmulQ b) = ν) : ((μ.prod ν).map mulP).map (lmulQ a) = (μ.prod ν).map mulP := by sorry
