-- Prove2me | Theorems.hex_1f.hex_ee.Thm_P2M_Formalism_MainNotions_UnusedSlot80_CrC__D_smulA__23446fd21a52
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_CrC__D_smulA__23446fd21a52
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:27:00.650072+00:00
-- url     : https://prove2.me/theorems/1fee166c-a546-472c-b278-4603b661a5e6
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Cr C  D smul A  23446fd21a52: P2 M Formalism Main Notions Unused Slot80 Cr C  D smul A  23446fd21a52
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Cr C  D smul A  23446fd21a52 construction uses the P2 M Formalism Main Notions Unused Slot80 Cr C  D smul A  23446fd21a52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowerZeroEqQ.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowerZeroEqQ.lean#L22-L25

import Definitions.hex_62.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_VanishOfXU
import Definitions.hex_2b.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerZeroEqQ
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.CrC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup PowerSeries TensorProduct
  Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B))

theorem P2M_Formalism_MainNotions_UnusedSlot80_CrC__D_smulA__23446fd21a52 (T : LocLat G Qp LL O) (a : LetA O n) (x : W.DD T) :
    W.φD T (a • x) = W.φA a • W.φD T x := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«CrC».«φD_smulA'» := P2M_Formalism_MainNotions_UnusedSlot80_CrC__D_smulA__23446fd21a52
