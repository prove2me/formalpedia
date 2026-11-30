-- Prove2me | Theorems.hex_32.hex_09.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_hasSubst____79d6cca9c115
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_hasSubst____79d6cca9c115
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:22:47.318386+00:00
-- url     : https://prove2.me/theorems/320987fb-4c49-547a-a66f-d77508226321
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains Sh ZT has Subst    79d6cca9c115: P2 M Formalism Main Notions Ramified Coefficient Chains Sh ZT has Subst    79d6cca9c115
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains Sh ZT has Subst    79d6cca9c115 construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains Sh ZT has Subst    79d6cca9c115 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingHypothesesOfCrystalline.lean#L108-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingHypothesesOfCrystalline.lean#L108-L108

import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_79.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX TCase IsTrunc InI IsSer IsRem eY PolesFin)
open Formalism.MainNotions.LiftingTheory (qp pk CaseA)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable (hz : PowerSeries.constantCoeff W.π₀₁ = 0)
include hz

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_hasSubst____79d6cca9c115 : PowerSeries.HasSubst W.π₀₁ := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«Sh».«ZT».«hasSubst_π₀» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_hasSubst____79d6cca9c115
