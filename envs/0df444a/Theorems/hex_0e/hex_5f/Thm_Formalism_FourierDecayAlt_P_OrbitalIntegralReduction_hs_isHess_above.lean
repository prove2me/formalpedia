-- Prove2me | Theorems.hex_0e.hex_5f.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_hs_isHess_above
-- name    : Formalism.FourierDecayAlt.P.OrbitalIntegralReduction.hs_isHess_above
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:28:08.788591+00:00
-- url     : https://prove2.me/theorems/0e5fe362-e550-4afb-96aa-09f76907d27a
-- title:
--   Orbital Integral Reduction: hs is Hess above
-- statement:
--   The Orbital Integral Reduction construction uses the hs is Hess above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbitalIntegralReduction.lean#L1341-L1352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbitalIntegralReduction.lean#L1341-L1352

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
variable {A : Type} [CommRing A]

theorem Formalism.FourierDecayAlt.P.OrbitalIntegralReduction.hs_isHess_above {n : ℕ} {t : A} {M : Matrix (Fin (n + 2)) (Fin (n + 2)) A} (h : IsHess t M) :
    IsHess t (M.submatrix (Fin.succAbove 1) Fin.succ) := by sorry
