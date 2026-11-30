-- Prove2me | Theorems.hex_05.hex_02.Thm_Formalism_MainNotions_UnusedSlot35_ExtCPf_coreExt_of
-- name    : Formalism.MainNotions.UnusedSlot35.ExtCPf.coreExt_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:22:34.747197+00:00
-- url     : https://prove2.me/theorems/05028e9a-cc0b-5949-aca0-18a2db65524d
-- title:
--   Ext CPf: core Ext of
-- statement:
--   The Ext CPf construction uses the core Ext of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExtensionInvariantClause.lean#L47-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExtensionInvariantClause.lean#L47-L142

import Mathlib
import Definitions.hex_ca.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtensionClauses
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_8e.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtensionInvariantClause
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot35 Formalism.MainNotions.UnusedSlot35.ExtCPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LiftingTheory
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA] [Algebra O RW]
    {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}

theorem Formalism.MainNotions.UnusedSlot35.ExtCPf.coreExt_of (W : LocWach PD LL O v n) (E : EtTie W RA RW inclR φR gR πA)
    (h8 : Formalism.MainNotions.DeltaInvariantLattices.WachMaxJumpBound W) (hH : Formalism.MainNotions.ElementDenominator.coreHerrExt W) : coreExt W := by sorry
