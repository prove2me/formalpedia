-- Prove2me | Theorems.hex_0b.hex_b2.Thm_Formalism_MainNotions_InverseNormDecayBounds_gN_rpow_le
-- name    : Formalism.MainNotions.InverseNormDecayBounds.gN_rpow_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:26.030014+00:00
-- url     : https://prove2.me/theorems/0bb24835-7eb4-5d56-9eef-9130ee219fa9
-- title:
--   Inverse Norm Decay Bounds: g N rpow le
-- statement:
--   The Inverse Norm Decay Bounds construction uses the g N rpow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/DecayZeroRight/NormDec.lean#L32-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/DecayZeroRight/NormDec.lean#L32-L60

import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_65.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_DecayZeroRight_NormDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InverseNormDecayBounds
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma₄
variable {k r : ℕ}

theorem Formalism.MainNotions.InverseNormDecayBounds.gN_rpow_le {x y g : Formalism.FourierDecayAlt.B.Mat k r} (hx : x ∈ UH (Hpk k r)) (hy : y ∈ UH (Hpk k r))
    (hg : g ∈ UH (Hpk k r)) {a : ℝ} (ha : 0 ≤ a) :
    Formalism.FourierDecayAlt.B.gN (y⁻¹ * x * g) ^ (-a) ≤
      (Formalism.FourierDecayAlt.B.gN y * Formalism.FourierDecayAlt.B.gN g) ^ a * Formalism.FourierDecayAlt.B.gN x ^ (-a) := by sorry
