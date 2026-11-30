-- Prove2me | Theorems.hex_34.hex_4c.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData__A_unif_2d8a73cb3255
-- name    : P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData__A_unif_2d8a73cb3255
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:31:35.672252+00:00
-- url     : https://prove2.me/theorems/344c4e94-dd7f-5d63-8bc8-e10953798851
-- title:
--   P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data  A unif 2d8a73cb3255: P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data  A unif 2d8a73cb3255
-- statement:
--   The P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data  A unif 2d8a73cb3255 construction uses the P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data  A unif 2d8a73cb3255 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L854-L860
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L854-L860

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
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2 PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData__A_unif_2d8a73cb3255 (k : ℕ) (i : ZMod n) : ((W.φA ^ k) W.π₀) i = ((W.φA ^ k) W.π₀) 0 := by sorry

alias «Formalism».«MainNotions».«CrystallineLiftingInputs».«truncatedSeriesData».«φA_unif» := P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData__A_unif_2d8a73cb3255
