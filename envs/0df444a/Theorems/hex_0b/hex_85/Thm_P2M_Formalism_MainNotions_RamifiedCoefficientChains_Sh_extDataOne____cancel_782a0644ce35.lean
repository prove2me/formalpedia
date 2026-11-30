-- Prove2me | Theorems.hex_0b.hex_85.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_extDataOne____cancel_782a0644ce35
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_extDataOne____cancel_782a0644ce35
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:35:14.648492+00:00
-- url     : https://prove2.me/theorems/0b85e48d-c167-48a3-a00f-c7de0dbf8e18
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains Sh ext Data One    cancel 782a0644ce35: P2 M Formalism Main Notions Ramified Coefficient Chains Sh ext Data One    cancel 782a0644ce35
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains Sh ext Data One    cancel 782a0644ce35 construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains Sh ext Data One    cancel 782a0644ce35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExtDataOneMapSmulO.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExtDataOneMapSmulO.lean#L27-L32

import Definitions.hex_01.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusMemPullbackOfInvariant
import Definitions.hex_5e.hex_4d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtDataOneMapSmulO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.LiftingTheory Formalism.MainNotions.CrystallineLiftingInputs
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_extDataOne____cancel_782a0644ce35 (W : LocWach PD LL O v n) (R : lifta_Ring W) {T : LocLat G Qp LL O}
    (x : W.DD T) (h : W.π₀ • x = 0) : x = 0 := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«Sh».«extDataOne_π₀_cancel» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_extDataOne____cancel_782a0644ce35
