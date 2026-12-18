-- Prove2me | Theorems.hex_47.hex_6a.Thm_GlobalTheory_PairTerm_isHomogeneous_aeval_of_weighted
-- name    : GlobalTheory.PairTerm.isHomogeneous_aeval_of_weighted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T07:15:40.329883+00:00
-- url     : https://prove2.me/theorems/476a8450-fc01-506e-80e4-35fa2a0eea1f
-- title:
--   Pair Term: is Homogeneous aeval of weighted
-- statement:
--   The Pair Term construction uses the is Homogeneous aeval of weighted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TerminalChainOfHyp.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TerminalChainOfHyp.lean#L71-L80

import Mathlib
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_ac.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairStatementOfHeightAlterationStatement
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TerminalChainOfHyp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairTerm

theorem GlobalTheory.PairTerm.isHomogeneous_aeval_of_weighted {σ τ : Type} (w : σ → ℕ) (f : σ → MvPolynomial τ ℚ)
    (hf : ∀ s, (f s).IsHomogeneous (w s)) {m : ℕ} {G : MvPolynomial σ ℚ} (hG : G.IsWeightedHomogeneous w m) :
    (aeval f G).IsHomogeneous m := by sorry
