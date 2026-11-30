-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.block_relation_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:19.54373+00:00
-- url     : https://prove2.me/submissions/341f99e8-6316-4fa0-919b-ada24f63cf3a

import Definitions.hex_fd.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableEmbeddingLevM
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Theorems.hex_ba.hex_b6.Thm_Formalism_FourierDecayAlt_P_PBH_brel_sub
import Theorems.hex_7d.hex_82.Thm_Formalism_FourierDecayAlt_P_PBH_brel_smul
import Theorems.hex_17.hex_84.Thm_Formalism_FourierDecayAlt_P_PBH_brel_one
import Theorems.hex_6b.hex_7d.Thm_Formalism_FourierDecayAlt_P_PBH_block_relation_basisP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {T : V →ₗ[ℂ] V'}
  {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (a : S) (D : ℂ) : BRel T (Wd.Rh0 (A := Pr V) a D) (Wd.Rh0 (A := Pr V') a D) := by
  unfold Wd.Rh0
  exact brel_smul _ (brel_sub (brel_smul _ brel_one) (block_relation_basisP a))
end Formalism.FourierDecayAlt.P.PBH
