-- Prove2me | solution 1 for Formalism.MainNotions.AlgebraicJets.choice_possible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:57:45.126362+00:00
-- url     : https://prove2.me/submissions/2837cf2d-6bc4-4f35-810d-45485c478bb8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_8a.hex_54.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlgebraicJets
import Theorems.hex_a8.hex_7c.Thm_Formalism_MainNotions_AlgebraicJets_exists_LL
import Theorems.hex_d3.hex_14.Thm_Formalism_MainNotions_AlgebraicJets_entAlgAll_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.AlgebraicJets
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
namespace Formalism.MainNotions.AlgebraicJets
theorem _root_.solution (D : D7) (Tw : TwForms D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (e : FamE D) (hc : Crv D cc δ)
    (hg : GaloisThetaProperties D) (ht : natTie D cc δ e) (h1 : TiesMem D cc δ e) (h2 : TiesTw D Tw cc δ e) (hfin : muFin D) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ Set.range D.what₂.embLL ⊆ (F : Set ℂ) ∧
      (∀ u, ∀ i < D.R.m, EntIn (D.fm u) i (F : Set ℂ)) ∧ ∀ u w, ∀ i < D.R.m, EntIn (Tw.fm u (D.what₂.muAt w)) i (F : Set ℂ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h0, -, ha, -⟩ := hg
  exact exists_LL D Tw hfin (entAlgAll_of D Tw cc δ e hc h0 ha ht h1 h2)
end Formalism.MainNotions.AlgebraicJets
