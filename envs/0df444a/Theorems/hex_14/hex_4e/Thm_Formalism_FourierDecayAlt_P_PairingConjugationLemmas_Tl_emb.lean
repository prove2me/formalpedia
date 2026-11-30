-- Prove2me | Theorems.hex_14.hex_4e.Thm_Formalism_FourierDecayAlt_P_PairingConjugationLemmas_Tl_emb
-- name    : Formalism.FourierDecayAlt.P.PairingConjugationLemmas.Tl_emb
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:00:05.495729+00:00
-- url     : https://prove2.me/theorems/144e8531-75b8-4900-86f7-1dd5eb002aad
-- title:
--   Pairing Conjugation Lemmas: Tl emb
-- statement:
--   The Pairing Conjugation Lemmas construction uses the Tl emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PairingTriangular.lean#L207-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PairingTriangular.lean#L207-L207

import Definitions.hex_68.hex_16.Def_Formalism_HermitianCurvature_LatticeHerglotzBound
import Definitions.hex_33.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerglotzLowerSemicontinuous
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PairingConjugationLemmas
open MeasureTheory Filter Topology Finset Module Formalism.FourierDecayAlt.crystallineComparison
noncomputable section
variable {f : ℕ}
variable (La : Submodule ℤ (V f)) [DiscreteTopology La] [IsZLattice ℝ La]

theorem Formalism.FourierDecayAlt.P.PairingConjugationLemmas.Tl_emb : MeasurableEmbedding (Tl La) := by sorry
