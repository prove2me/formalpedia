-- Prove2me | Theorems.hex_2a.hex_0f.Thm_Formalism_L2_S0x_enlarge_closed
-- name    : Formalism.L2.S0x_enlarge_closed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:42.083728+00:00
-- url     : https://prove2.me/theorems/2a0f5184-b3da-52ce-bdbc-026f6d2bb990
-- title:
--   L2: S0x enlarge closed
-- statement:
--   The L2 construction uses the S0x enlarge closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L325-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L325-L354

import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.TwC Polynomial
open scoped TensorProduct NNReal
open Formalism Formalism.L2

theorem Formalism.L2.S0x_enlarge_closed (D : D7) (S : Finset (HeightOneSpectrum (𝓞 D.host.E)))
    (hS : ∀ P P', P ∈ S → IsConjPl D.host P P' → P' ∈ S) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 D.host.E)), S ⊆ S' ∧ (∀ P P', P ∈ S' → IsConjPl D.host P P' → P' ∈ S') ∧
      (∀ (p : ℕ), p.Prime → p ∣ Ideal.absNorm D.host.ccK → placesOver D.host.E p ⊆ ↑S') ∧
      placesOver D.host.E (Formalism.MainNotions.AbsolutelyIrreducibleSpan.q0 D) ⊆ ↑S' ∧ placesOver D.host.E 2 ⊆ ↑S' ∧
      (∀ (p : ℕ), p.Prime → p ∣ (NumberField.discr D.host.E).natAbs → placesOver D.host.E p ⊆ ↑S') := by sorry
