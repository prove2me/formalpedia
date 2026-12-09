-- Prove2me | Theorems.hex_29.hex_03.Thm_GlobalTheory_FrameConstMove_perC_match
-- name    : GlobalTheory.FrameConstMove.perC_match
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:18:07.590948+00:00
-- url     : https://prove2.me/theorems/2903ff08-5328-5aa2-8edf-27c3ae6262a4
-- title:
--   Frame Const Move: per C match
-- statement:
--   The Frame Const Move construction uses the per C match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OscillatorModelValuesSecond.lean#L184-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OscillatorModelValuesSecond.lean#L184-L196

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_fd.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationLiftEqLevelMoveUnitConst
import Definitions.hex_35.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevMemCuspA
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_3d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermCColMulVec
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmulStatement
import Definitions.hex_26.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryComponentFrameMarkingUniformisation
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevel
import Definitions.hex_0f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFormCompatBaseEmbedding
import Definitions.hex_32.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevAgreesOfIsLift
import Definitions.hex_92.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramNegTransposeDiag
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelAtEachIndex
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrMoveValues
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_1e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreUnitFrameUniformisation
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Definitions.hex_35.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CastFrMemDom
import Definitions.hex_94.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesSecond
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameConstMove
open NumberField Matrix Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.LevelCusp
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X X' : Data E r}

theorem GlobalTheory.FrameConstMove.perC_match {δ : GL (Fin r) E} (h : IsMatch X X' δ) (x : Frame X.Ψ r) (u : (E →+* ℂ) → Fin r → ℂ)
    (τ : X.Ψ) (a : Fin r) :
    perC X' (lact δ (castFr h.psi x)) (fun τ => δ.1.map τ.1 *ᵥ u τ.1) (⟨τ.1, h.psi.le τ.2⟩, a) =
      perC X x (fun τ => u τ.1) (τ, a) := by sorry
