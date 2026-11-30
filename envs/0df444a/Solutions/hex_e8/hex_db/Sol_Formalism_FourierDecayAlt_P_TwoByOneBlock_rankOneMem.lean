-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TwoByOneBlock.rankOneMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T19:42:41.862804+00:00
-- url     : https://prove2.me/submissions/5a18c3ba-1142-4136-a013-660cd64e08ff

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Theorems.hex_77.hex_43.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_jV_wbPart
import Theorems.hex_51.hex_68.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mulVec_jV
import Theorems.hex_90.hex_af.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_jV
import Theorems.hex_30.hex_c2.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mul
import Theorems.hex_d3.hex_6d.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_UHb_mul
import Theorems.hex_27.hex_f5.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_UHb_inv
import Theorems.hex_a0.hex_f6.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_inv
import Theorems.hex_88.hex_57.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_UWb_iff
import Theorems.hex_99.hex_9c.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_UWset_iff
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_f8.hex_f9.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_inv_fix
import Theorems.hex_b0.hex_29.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_mul
import Theorems.hex_46.hex_d7.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_emb_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TwoByOneBlock
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.TwoByOneBlock
theorem _root_.solution : RankOneMem := by
  intro k r z z' μsec hz hz' hsec ζ hζ h hh h' hh'
  obtain ⟨hU, hval⟩ := hsec.2 ζ hζ
  have hU' : μsec ζ ∈ UH (Hb k) := hU
  obtain ⟨η, hη, hηz, rfl⟩ := (UWset_iff hz h).1 hh
  obtain ⟨η', hη', hηz', rfl⟩ := (UWset_iff hz' h').1 hh'
  rw [emb_inv hη, ← emb_mul, ← emb_mul]
  refine ⟨(UWb_iff _).2 ⟨_, UHb_mul (UHb_mul (UHb_inv hη).2 hU') hη', rfl⟩, ?_⟩
  conv_lhs => rw [← jV_wbPart hz', ← jV_wbPart hz]
  rw [emb_mulVec_jV, herm_jV, ← Matrix.mulVec_mulVec, hηz', ← Matrix.mulVec_mulVec]
  conv_lhs => rw [← inv_fix hη hηz]
  rw [herm_UH (UHb_inv hη).2, hval]
end Formalism.FourierDecayAlt.P.TwoByOneBlock
