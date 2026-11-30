-- Prove2me | Theorems.hex_2f.hex_47.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_meas_map_of
-- name    : Formalism.MainNotions.LocalOrbitGerms.Grp.meas_map_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:45:23.150872+00:00
-- url     : https://prove2.me/theorems/2f478e0f-22c6-514f-a5e8-29588995aad8
-- title:
--   Grp: meas map of
-- statement:
--   The Grp construction uses the meas map of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalOrbitGerms.lean#L607-L624
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalOrbitGerms.lean#L607-L624

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Grp
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

theorem Formalism.MainNotions.LocalOrbitGerms.Grp.meas_map_of {P : Fin n × Fin n → Prop} [DecidablePred P] {H : Subgroup (GL (Fin n) K)}
    (hc : IsCoord P H) (hS : TriangularShearMeasurePreserving) (μ : Measure K) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (f : H → H) (hf : Continuous f)
    (hdep : ∀ (i : {p // P p}) (x x' : {p // P p} → K), (∀ j : {p // P p}, rk j.1 < rk i.1 → x j = x' j) →
      ((f (homeo hc x) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i.1.1 i.1.2 - x i =
        ((f (homeo hc x') : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i.1.1 i.1.2 - x' i) :
    Measure.map f (meas hc μ) = meas hc μ := by sorry
