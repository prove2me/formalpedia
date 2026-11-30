-- Prove2me | Theorems.hex_2a.hex_47.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qK_mem
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.qK_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:24:45.639865+00:00
-- url     : https://prove2.me/theorems/2a47da03-0762-4eac-8c7f-fbe7e4d46470
-- title:
--   Local Length Bound: q K mem
-- statement:
--   The Local Length Bound construction uses the q K mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/LengthBoundOfHypotheses.lean#L56-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/LengthBoundOfHypotheses.lean#L56-L81

import Definitions.hex_59.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_InIZero
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_32.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ContentBoundLevel
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_6a.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LemmaDN0
import Definitions.hex_30.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LengthBoundOfHypotheses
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.qK_mem [IsDomain O] (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W)
    (T : LocLat G Qp LL O) {c : ZMod n} {Bn η : ℕ}
    (hM : ∀ z ∈ W.Nl T (c - 1), W.Q ^ Bn • W.φD T z ∈ W.N T) {x : W.DD T}
    (hx : Formalism.MainNotions.RamifiedCoefficientChains.S9.QPowSmulMemPullback W T c η x) : W.Q ^ (η + Bn) • x ∈ W.N T := by sorry
