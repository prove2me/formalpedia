-- Prove2me | Theorems.hex_1e.hex_66.Thm_GlobalTheory_SeesawSmall_seesaw_small
-- name    : GlobalTheory.SeesawSmall.seesaw_small
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T06:16:01.652345+00:00
-- url     : https://prove2.me/theorems/1e6670bd-0bef-56fe-8754-f8a97baca6af
-- title:
--   Seesaw Small: seesaw small
-- statement:
--   The Seesaw Small construction uses the seesaw small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSquareProductRouteBEqExternalProduct.lean#L125-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSquareProductRouteBEqExternalProduct.lean#L125-L225

import Mathlib
import Definitions.hex_23.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargets
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjWeilDatumViaAdjointExchangedPair
import Definitions.hex_9a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsWeilDatumConjNegHermitianSpaces
import Definitions.hex_80.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroAtZero
import Definitions.hex_17.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedHermitianFormQuadSumEqTrace
import Definitions.hex_3e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSquareProductRouteBEqExternalProduct
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.RouteSeesaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeesawSmall
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.MixModel GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation
variable {D : D7}
set_option maxHeartbeats 1000000

theorem GlobalTheory.SeesawSmall.seesaw_small {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {μ₀ : T} (hL : L.Is μ₀)
    (W : G.Weil) (t : T) {i j : ℕ} (hi : i + 1 ≤ D.R.m) (hj : j + 1 ≤ D.R.m)
    (ω : GA D (spW₁ G i j) × GA D (GlobalTheory.Doubling.hsum (spV G i j) (spV₁ G i j)) →*
      Module.End ℂ (WO (spW₁ G i j) (GlobalTheory.Doubling.hsum (spV G i j) (spV₁ G i j)) → ℂ))
    (hω : IsWeilDatumO W.ψ (spW₁ G i j) (GlobalTheory.Doubling.hsum (spV G i j) (spV₁ G i j)) (alpha G t i j)
      (alpha G t i j / beta G i j) ω)
    (f₁ : WO (G.pS (.mu t i j)) (G.pT (.mu t i j)) → ℂ) (f₂ : WO (G.pS (.chi i j)) (G.pT (.chi i j)) → ℂ)
    (hf₁ : IsThetaFunO W.ψ (G.pS (.mu t i j)) (G.pT (.mu t i j)) f₁)
    (hf₂ : IsThetaFunO W.ψ (G.pS (.chi i j)) (G.pT (.chi i j)) f₂) :
    IsThetaFunO W.ψ (spW₁ G i j) (GlobalTheory.Doubling.hsum (spV G i j) (spV₁ G i j))
        (box2 f₁ (adjFn (spW₁ G i j) (spV₁ G i j) f₂)) ∧
      ∀ (g : GA D (spV G i j)) (u : GA D (spW₁ G i j)) (g₁ : GA D (spV₁ G i j)),
        W.kerA (.down t i j) f₁ g u * W.kerA (.right i j) f₂ u g₁ =
          xiV G i j g * xiV₁ G t i j g₁ *
            thetaKO ω u (GlobalTheory.SquareComm.blk _ _ (g, g₁)) (box2 f₁ (adjFn (spW₁ G i j) (spV₁ G i j) f₂)) := by sorry
