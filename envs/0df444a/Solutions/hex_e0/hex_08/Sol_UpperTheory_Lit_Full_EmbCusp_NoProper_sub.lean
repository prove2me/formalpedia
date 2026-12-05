-- Prove2me | solution 1 for UpperTheory.Lit.Full.EmbCusp.NoProper.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:48:57.900147+00:00
-- url     : https://prove2.me/submissions/f28e9233-56a4-43db-87d1-afccc8af1c45

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_1d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMultiplicityProductZero
import Definitions.hex_19.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingParIndOfJacquetNontrivial
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Definitions.hex_c7.hex_7a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ExistsJacQuot
import Theorems.hex_f5.hex_c8.Thm_UpperTheory_Lit_Full_EmbCusp_exists_mk
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_82.hex_b8.Thm_GlobalTheory_JHMult_jhMult_sub_add_quot
import Theorems.hex_53.hex_c7.Thm_GlobalTheory_UnitaryLieComplexification_exists_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Full UpperTheory.Lit.Full.EmbCusp
variable {G H V Y : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
namespace UpperTheory.Lit.Full.EmbCusp
namespace NoProper
theorem _root_.solution {τ : Representation ℂ G Y} {μ : Representation ℂ G V} (hτ : τ.IsIrreducible)
    (h : IsSubquotient τ μ) (hn : NoProper τ μ) (X : Subrepresentation μ) (hX : X ≠ ⊥) :
    IsSubquotient τ X.toRepresentation := by
  obtain ⟨q, hq, hqX⟩ := exists_mk X
  have h1 := hn _ _ q hq fun hi => hX (le_bot_iff.1 fun v hv =>
    (injective_iff_map_eq_zero _).1 hi v ((hqX v).2 hv))
  have h2 := jhMult_ne_zero_iff.2 h
  rw [jhMult_sub_add_quot hτ X, not_not.1 (mt jhMult_ne_zero_iff.1 h1), add_zero] at h2
  exact jhMult_ne_zero_iff.1 h2
end NoProper
end UpperTheory.Lit.Full.EmbCusp
