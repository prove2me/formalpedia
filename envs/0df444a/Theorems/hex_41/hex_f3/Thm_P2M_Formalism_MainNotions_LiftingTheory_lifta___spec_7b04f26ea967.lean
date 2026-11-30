-- Prove2me | Theorems.hex_41.hex_f3.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta___spec_7b04f26ea967
-- name    : P2M_Formalism_MainNotions_LiftingTheory_lifta___spec_7b04f26ea967
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:14:22.128674+00:00
-- url     : https://prove2.me/theorems/41f33354-165f-5411-b874-1588c5103a69
-- title:
--   P2 M Formalism Main Notions Lifting Theory lifta   spec 7b04f26ea967: P2 M Formalism Main Notions Lifting Theory lifta   spec 7b04f26ea967
-- statement:
--   The P2 M Formalism Main Notions Lifting Theory lifta   spec 7b04f26ea967 construction uses the P2 M Formalism Main Notions Lifting Theory lifta   spec 7b04f26ea967 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L961-L964
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L961-L964

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem P2M_Formalism_MainNotions_LiftingTheory_lifta___spec_7b04f26ea967 (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (c : W.EE)
    (hc : algebraMap (LetA O n) W.EE W.π₀ * c = 1) (y : W.DD T) :
    W.π₀ • lifta_δ W T c y = W.γ T y - y := by sorry

alias «Formalism».«MainNotions».«LiftingTheory».«lifta_δ_spec» := P2M_Formalism_MainNotions_LiftingTheory_lifta___spec_7b04f26ea967
