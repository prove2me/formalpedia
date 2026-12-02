-- Prove2me | Theorems.hex_3c.hex_20.Thm_UpperTheory_Lit_Bur_KShift_lowSpan_le_ann
-- name    : UpperTheory.Lit.Bur.KShift.lowSpan_le_ann
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:50.746129+00:00
-- url     : https://prove2.me/theorems/3c206eb5-8428-5420-8cf7-6650d4d2f379
-- title:
--   KShift: low Span le ann
-- statement:
--   The KShift construction uses the low Span le ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/KShift.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/KShift.lean#L59-L68

import Mathlib
import Definitions.hex_17.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_NsqEqRnSq
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_08.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_WeightsCompactStabilizer
import Definitions.hex_63.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_KShift
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil


set_option autoImplicit false
open scoped InnerProductSpace
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open CompanionTheory.D.gk.HwAlg (word word_nil word_cons)
open GlobalTheory.CompanionTheory.KLowSpan (kLowSpan KLower)
open PI.UpqRep (root)
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.KShift
variable {n : ℕ} {ε : Fin n → Bool}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {E : Fin n → Fin n → Module.End ℂ V}

theorem UpperTheory.Lit.Bur.KShift.lowSpan_le_ann (hE : GlRel E) (hU : KUnit ε E) {μ : Fin n → ℝ} {x v : V}
    (hx : KHighest ε E μ x) (hv : v ∈ annSub E x) : kLowSpan ε E v ≤ annSub E x := by sorry
