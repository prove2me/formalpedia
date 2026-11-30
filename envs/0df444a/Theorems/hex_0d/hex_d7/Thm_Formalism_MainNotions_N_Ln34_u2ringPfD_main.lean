-- Prove2me | Theorems.hex_0d.hex_d7.Thm_Formalism_MainNotions_N_Ln34_u2ringPfD_main
-- name    : Formalism.MainNotions.N.Ln34.u2ringPfD_main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:24:15.273658+00:00
-- url     : https://prove2.me/theorems/0dd78dff-ed5a-5ec8-8b74-73c156073b48
-- title:
--   Ln34: u2ring Pf D main
-- statement:
--   The Ln34 construction uses the u2ring Pf D main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U2ringPfDMain.lean#L25-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U2ringPfDMain.lean#L25-L400

import Mathlib
import Definitions.hex_59.hex_0c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffUniformiserZero
import Definitions.hex_10.hex_3d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfDMain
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
local notation "mkI" y => Ideal.Quotient.mk (DualFramesAlt.eigenRingInvariants.Ia y)

theorem Formalism.MainNotions.N.Ln34.u2ringPfD_main [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    {e s' : ℕ} {π' : LetA O n} {E : ZMod n → Polynomial O}
    (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W e s' π' E) (hs : 1 ≤ s') (hK : W.gamK = W.gam)
    (he : e ≤ finrank K₀ K) (c : ZMod n) (a : O) (ha : IsUnit a) (r : Fin e → O)
    (hrm : ∀ j, r j ∈ IsLocalRing.maximalIdeal O)
    (hE : E c = Polynomial.C a * ∏ j, (Polynomial.X - Polynomial.C (r j)))
    (hnr : ∀ (j : Fin e) (w₀ : O), IsUnit w₀ → ∀ t : ℕ, 0 < t →
      (1 + r j * w₀ * a * ∏ j' ∈ Finset.univ.erase j, (r j - r j')) ^ t ≠ 1)
    (h' : ℕ) (hh' : 1 ≤ h') :
    SecondPropositionRingInput W π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' c := by sorry
