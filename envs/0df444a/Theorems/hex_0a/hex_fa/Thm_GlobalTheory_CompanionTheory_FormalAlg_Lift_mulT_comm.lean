-- Prove2me | Theorems.hex_0a.hex_fa.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_mulT_comm
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.mulT_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:39:10.037928+00:00
-- url     : https://prove2.me/theorems/0afa2d50-8496-5648-be88-42aeb5aec007
-- title:
--   Lift: mul T comm
-- statement:
--   The Lift construction uses the mul T comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubPairRight.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubPairRight.lean#L94-L103

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X : Scheme.{0}} {R : Type} [CommRing R]
variable (I : Ideal R)
variable {ι : Type} (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))
  (N : ∀ e, LB (Y e).left) (D : ∀ e, Finset ι → (Y e).left.Opens) (d : ℤ)

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.mulT_comm (e : ℕ) (t : ℤ) (S : Finset ι) (σ τ : SecOn (pw (N e) d) (D e S))
    (x : Tm I Y N D d e t S) :
    mulT I Y N D d e (t + 1) S σ (mulT I Y N D d e t S τ x) =
      mulT I Y N D d e (t + 1) S τ (mulT I Y N D d e t S σ x) := by sorry
