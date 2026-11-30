-- Prove2me | Theorems.hex_2b.hex_57.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_InN_i_of_DL_21fc60c87a7b
-- name    : P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_InN_i_of_DL_21fc60c87a7b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:46:01.061621+00:00
-- url     : https://prove2.me/theorems/2b571710-22a3-55c9-bc70-c83a0af79843
-- title:
--   P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data In N i of DL 21fc60c87a7b: P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data In N i of DL 21fc60
-- statement:
--   The P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data In N i of DL 21fc60c87a7b construction uses the P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data In N i of DL 21fc60c87a7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L42-L44

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_InN_i_of_DL_21fc60c87a7b (T : LocLat G Qp LL O) (i : ZMod n) {x : W.DD T} (h : Formalism.MainNotions.CrystallineLiftingInputs.DL W T i x)
    (hN : x ∈ W.N T) : Formalism.MainNotions.LiftingTheory.InNΔi W T i x := by sorry

alias «Formalism».«MainNotions».«CrystallineLiftingInputs».«truncatedSeriesData».«InNΔi_of_DL» := P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_InN_i_of_DL_21fc60c87a7b
