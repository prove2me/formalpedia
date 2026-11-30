-- Prove2me | solution 1 for Formalism.MainNotions.AlgebraicJets.entAlgAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:23:50.073919+00:00
-- url     : https://prove2.me/submissions/f841bf3c-be85-4313-b772-ab60b14fb475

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
import Theorems.hex_b6.hex_31.Thm_Formalism_MainNotions_AlgebraicJets_stmt_entAlg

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
theorem _root_.solution (D : D7) (Tw : TwForms D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (e : FamE D) (hc : Crv D cc δ) (h0 : t0Ex D)
    (ha : useAlg D) (ht : natTie D cc δ e) (h1 : TiesMem D cc δ e) (h2 : TiesTw D Tw cc δ e) :
    entAlgAll D Tw := by
  refine ⟨fun u i hi => ?_, fun u w i hi => ?_⟩
  · obtain ⟨O, _, hO⟩ := h1 u
    exact stmt_entAlg (D.fm u) O cc δ e i hc h0 ha ht hi (hO i hi)
  · obtain ⟨O, hO⟩ := h2 u w
    exact stmt_entAlg (Tw.fm u (D.what₂.muAt w)) O cc δ e i hc h0 ha ht hi (hO i hi)
end Formalism.MainNotions.AlgebraicJets
