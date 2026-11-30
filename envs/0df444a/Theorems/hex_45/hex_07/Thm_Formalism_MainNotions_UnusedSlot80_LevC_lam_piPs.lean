-- Prove2me | Theorems.hex_45.hex_07.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lam_piPs
-- name    : Formalism.MainNotions.UnusedSlot80.LevC.lam_piPs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:49:29.475155+00:00
-- url     : https://prove2.me/theorems/45078c94-5e92-569a-b55e-5b20a57cc2f3
-- title:
--   Lev C: lam pi Ps
-- statement:
--   The Lev C construction uses the lam pi Ps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HorTrUnique.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HorTrUnique.lean#L28-L30

import Definitions.hex_62.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoprimeFrobeniusUniformizerPowers
import Definitions.hex_81.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_HorTrUnique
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup

theorem Formalism.MainNotions.UnusedSlot80.LevC.lam_piPs (A : ArcP n) (a : ZMod n) (e : ℕ) : abelian₂ W A a e ∈ PiPs W := by sorry
