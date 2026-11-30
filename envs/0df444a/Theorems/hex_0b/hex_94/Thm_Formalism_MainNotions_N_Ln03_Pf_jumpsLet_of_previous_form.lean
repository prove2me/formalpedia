-- Prove2me | Theorems.hex_0b.hex_94.Thm_Formalism_MainNotions_N_Ln03_Pf_jumpsLet_of_previous_form
-- name    : Formalism.MainNotions.N.Ln03.Pf.jumpsLet_of_previous_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:33:53.792144+00:00
-- url     : https://prove2.me/theorems/0b94d620-94a3-56ae-a1b6-f339cef9501c
-- title:
--   Pf: jumps Let of previous form
-- statement:
--   The Pf construction uses the jumps Let of previous form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfJumpsLet.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfJumpsLet.lean#L19-L21

import Definitions.hex_a3.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfJumpsBdd
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_19.hex_39.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfJumpsLet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}

theorem Formalism.MainNotions.N.Ln03.Pf.jumpsLet_of_previous_form {T : LocLat G Qp LL O} {M h : ZMod n → ℕ}
    (hJ : Formalism.MainNotions.LiftingTheory.JumpsLet W T M h) : Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T M h := by sorry
