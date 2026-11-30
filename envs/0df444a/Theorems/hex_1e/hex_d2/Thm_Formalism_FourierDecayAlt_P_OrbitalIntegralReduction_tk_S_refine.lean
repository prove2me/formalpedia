-- Prove2me | Theorems.hex_1e.hex_d2.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_tk_S_refine
-- name    : Formalism.FourierDecayAlt.P.OrbitalIntegralReduction.tk_S_refine
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:18:07.782092+00:00
-- url     : https://prove2.me/theorems/1ed21e85-8109-494e-ae87-e314f56d172c
-- title:
--   Orbital Integral Reduction: tk S refine
-- statement:
--   The Orbital Integral Reduction construction uses the tk S refine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbitalIntegralReduction.lean#L528-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbitalIntegralReduction.lean#L528-L551

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_38.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelExplicitFormula
import Definitions.hex_f7.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralLatticeRefinementIdentity
import Definitions.hex_81.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramKernelHermitian
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6 Formalism.FourierDecayAlt.P.A5x5 Formalism.FourierDecayAlt.P.A5x8 Formalism.FourierDecayAlt.P.A6x8 Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.OrbitalIntegralReduction
variable {V : Type} [AddCommGroup V]
variable [TopologicalSpace V] [IsTopologicalAddGroup V]

theorem Formalism.FourierDecayAlt.P.OrbitalIntegralReduction.tk_S_refine {V₀ M M' : AddSubgroup V} (h0 : Lat V₀) (hM : Lat M) (hM' : Lat M')
    (hle : M' ≤ M) (f : V → ℂ) (hf : ∀ v, ∀ l ∈ M, f (v + l) = f v) :
    tk_S V₀ M' f = tk_S V₀ M f := by sorry
