-- Prove2me | Theorems.hex_08.hex_04.Thm_Formalism_L2_SG_Pf_LocModel_LM_DeltaA_oint_isIntegral
-- name    : Formalism.L2.SG.Pf.LocModel.LM.DeltaA.oint_isIntegral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:55:31.157189+00:00
-- url     : https://prove2.me/theorems/0804d49c-642e-5e4c-a98c-71bae9647efa
-- title:
--   Delta A: oint is Integral
-- statement:
--   The Delta A construction uses the oint is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModel.lean#L21-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModel.lean#L21-L72

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel Formalism.L2.SG.Pf.LocModel.LM Formalism.L2.SG.Pf.LocModel.LM.DeltaA
open ValuativeRel
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[ℓ] K] [FiniteDimensional ℚ_[ℓ] K]
  [Algebra ℤ_[ℓ] K] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K]

theorem Formalism.L2.SG.Pf.LocModel.LM.DeltaA.oint_isIntegral (hc : Continuous (algebraMap ℚ_[ℓ] K)) {t : K} (ht : t ∈ 𝒪[K]) :
    IsIntegral ℤ_[ℓ] t := by sorry
