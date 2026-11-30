-- Prove2me | solution 1 for Formalism.L2.Geo.Rec.StarEmbeddingNorm.re_ePl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:31:57.024139+00:00
-- url     : https://prove2.me/submissions/7569dd9a-cff4-4601-9ae9-26e6eebb4a86

import Definitions.hex_7b.hex_0e.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_SumUliftFinsetFinTwoExpand
import Definitions.hex_b0.hex_9f.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_TransferenceGivesSecondBound
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Theorems.hex_bf.hex_78.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_ePl_embedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace Module Matrix Formalism.BasicNotions
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Rec Formalism.L2.Geo.Rec.StarEmbeddingNorm
variable (D : D7)
namespace Formalism.L2.Geo.Rec.StarEmbeddingNorm
theorem _root_.solution (τ : D.what₂.Tau) (z : D.host.E) :
    ((ePl D τ).embedding z).re = (DV.tauEmb D τ z).re := by
  rcases ePl_embedding D τ with h | h <;> rw [h]
  rw [ComplexEmbedding.conjugate_coe_eq, Complex.conj_re]
end Formalism.L2.Geo.Rec.StarEmbeddingNorm
