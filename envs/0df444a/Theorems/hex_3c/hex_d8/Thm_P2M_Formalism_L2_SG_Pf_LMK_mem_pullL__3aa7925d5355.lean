-- Prove2me | Theorems.hex_3c.hex_d8.Thm_P2M_Formalism_L2_SG_Pf_LMK_mem_pullL__3aa7925d5355
-- name    : P2M_Formalism_L2_SG_Pf_LMK_mem_pullL__3aa7925d5355
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:27:59.032209+00:00
-- url     : https://prove2.me/theorems/3cd858e3-d035-5029-af31-a791fcc9385d
-- title:
--   P2 M Formalism L2 SG Pf LMK mem pull L  3aa7925d5355: P2 M Formalism L2 SG Pf LMK mem pull L  3aa7925d5355
-- statement:
--   The P2 M Formalism L2 SG Pf LMK mem pull L  3aa7925d5355 construction uses the P2 M Formalism L2 SG Pf LMK mem pull L  3aa7925d5355 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L986-L992
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L986-L992

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}

theorem P2M_Formalism_L2_SG_Pf_LMK_mem_pullL__3aa7925d5355 {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    (T T' i s : ℕ) (p : PlF D) (x : D.host.E) :
    x ∈ (pullS M δ T T' i s p).L' ↔
      (((uU δ p i s)⁻¹ : (D.s.atP p).Epˣ) : (D.s.atP p).Ep) * (D.s.atP p).ιE x ∈ (M p).R := by sorry

alias «Formalism».«L2».«SG».«Pf».«LMK».«mem_pullL'» := P2M_Formalism_L2_SG_Pf_LMK_mem_pullL__3aa7925d5355
