-- Prove2me | Theorems.hex_35.hex_93.Thm_P2M_Formalism_MainNotions_N_Ln17_PCutBoundGal_InFr___c33d773c4bfb
-- name    : P2M_Formalism_MainNotions_N_Ln17_PCutBoundGal_InFr___c33d773c4bfb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:04:34.353587+00:00
-- url     : https://prove2.me/theorems/3593028b-75e3-506d-82ff-02beff6271f1
-- title:
--   P2 M Formalism Main Notions N Ln17 PCut Bound Gal In Fr   c33d773c4bfb: P2 M Formalism Main Notions N Ln17 PCut Bound Gal In Fr   c33d773c4bfb
-- statement:
--   The P2 M Formalism Main Notions N Ln17 PCut Bound Gal In Fr   c33d773c4bfb construction uses the P2 M Formalism Main Notions N Ln17 PCut Bound Gal In Fr   c33d773c4bfb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InIOfMemPi0Lattice.lean#L154-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InIOfMemPi0Lattice.lean#L154-L157

import Definitions.hex_7a.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsRhoZeroOfPi0
import Definitions.hex_b9.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InIOfMemPi0Lattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.FrobeniusPowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17 Formalism.MainNotions.N.Ln17.PCutBoundGal
open Formalism.MainNotions.N.Ln17.PCutBoundRep Formalism.MainNotions.N.Ln17.PCutBoundRho
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_Ln17_PCutBoundGal_InFr___c33d773c4bfb (hR : GS.RD W) (A : ArcP n) {a : ZMod n} {e : ℕ} {f : W.EE} (h : InFr W a 1 (abelian₂ W A a e) f) :
    InFr W a 1 (abelian₂ W A a e) (W.γE W.gam f) := by sorry

alias «Formalism».«MainNotions».«N».«Ln17».«PCutBoundGal».«InFr_γ» := P2M_Formalism_MainNotions_N_Ln17_PCutBoundGal_InFr___c33d773c4bfb
