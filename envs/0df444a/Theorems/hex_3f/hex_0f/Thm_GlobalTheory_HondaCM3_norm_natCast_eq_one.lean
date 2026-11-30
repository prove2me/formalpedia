-- Prove2me | Theorems.hex_3f.hex_0f.Thm_GlobalTheory_HondaCM3_norm_natCast_eq_one
-- name    : GlobalTheory.HondaCM3.norm_natCast_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:03:44.630632+00:00
-- url     : https://prove2.me/theorems/3f0fed99-74c0-5e1d-a96d-253239f681d7
-- title:
--   Honda CM3: norm nat Cast eq one
-- statement:
--   The Honda CM3 construction uses the norm nat Cast eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OneSubTwoOmegaSq.lean#L43-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OneSubTwoOmegaSq.lean#L43-L63

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_e5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmMultiplierIntegralSeriesAtInertPrimeProofStatement
import Definitions.hex_61.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightTwoFormalGroupUnramifiedMultiplierStatement
import Definitions.hex_54.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FormalGroupHeightLeTwoGoodReductionStatement
import Definitions.hex_f6.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsIntegralHondaLogarithmPairShortWeierstrassStatement
import Definitions.hex_f0.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MaxUnramifiedResidueAlgClosedAndFrobeniusLiftStatement
import Definitions.hex_93.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHomotheticPeriodPairLatticeStatement
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_35.hex_e6.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_FinalOfNRDense
import Definitions.hex_51.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneSubTwoOmegaSq
import Theorems.hex_dc.hex_8c.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_norm_natCast_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.HondaCM3

theorem GlobalTheory.HondaCM3.norm_natCast_eq_one {K : Type} [NormedField K] [IsUltrametricDist K] (l n : ℕ)
    (hl : ‖(l : K)‖ < 1) (hcop : Nat.Coprime n l) : ‖(n : K)‖ = 1 := by sorry
