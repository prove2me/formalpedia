-- Prove2me | Theorems.hex_38.hex_54.Thm_Formalism_MainNotions_TraceSpectra_chain_core
-- name    : Formalism.MainNotions.TraceSpectra.chain_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T08:52:04.377777+00:00
-- url     : https://prove2.me/theorems/38540d44-15b4-5fb0-a022-4216d5bca930
-- title:
--   Trace Spectra: chain core
-- statement:
--   The Trace Spectra construction uses the chain core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AevalValuation/MemSupportedOf.lean#L201-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AevalValuation/MemSupportedOf.lean#L201-L276

import Definitions.hex_70.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_PlDefs
import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Definitions.hex_04.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RenameMemSupported
import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
import Definitions.hex_cd.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemLin
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_ce.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_MemSupportedOf
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TraceSpectra
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G3 Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J] [NeZero r]
  (Dt : SignedChainData p O r J)

theorem Formalism.MainNotions.TraceSpectra.chain_core (hNN : ValNN) (hPM : PhMon) (hFP : FdigPh) (hFS : FdigSum) (hP : ∀ j m, 0 < Dt.P j m)
    (j : ZMod J) (i : Fin (Dt.nch j))
    (hch : ∀ x, x ∈ Dt.chainML j i ↔ (∃ m : Fin r, x = ML.wc (j - 1) m) ∨
      (∃ l : Fin (Dt.nL j), x = ML.ll j l ∧ l.val < i.val))
    (rho : (ZMod J × Fin r) × Fin r → ℕ) (b : TL J Dt.nL r × Fin r →₀ ℕ)
    (hb : ∀ (l : Fin (Dt.nL j)) (a : Fin r), Dt.sgn j l = false → b (⟨j, Sum.inl l⟩, a) = 0)
    (Pi' : MvPolynomial (ML J Dt.nL r × Fin r) (KK O))
    (hsupp : Pi' ∈ supported (KK O) {v | ∀ (j' : ZMod J) (m : Fin r) (h : 1 ≤ m.val), v.1 ≠ ML.tp j' m h})
    (T : WithTop ℤ) (hval : T ≤ valS Dt.modelLet (Dt.chainML j i) Pi') :
    T ≤ valS Dt.modelLet (Dt.chainML j i) (Dt.Fdig rho (monomial b 1 * Dt.ph Pi')) := by sorry
