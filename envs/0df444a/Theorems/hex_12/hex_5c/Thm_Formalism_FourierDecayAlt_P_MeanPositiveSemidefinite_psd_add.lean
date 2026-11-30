-- Prove2me | Theorems.hex_12.hex_5c.Thm_Formalism_FourierDecayAlt_P_MeanPositiveSemidefinite_psd_add
-- name    : Formalism.FourierDecayAlt.P.MeanPositiveSemidefinite.psd_add
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:54:18.405802+00:00
-- url     : https://prove2.me/theorems/125cc7f3-92df-4813-969c-e0a79ee7cad9
-- title:
--   Mean Positive Semidefinite: psd add
-- statement:
--   The Mean Positive Semidefinite construction uses the psd add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeanPositiveSemidefinite.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeanPositiveSemidefinite.lean#L25-L33

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_6c.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeanPositiveSemidefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6 Filter Topology
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MeanPositiveSemidefinite
variable {X : Type}

theorem Formalism.FourierDecayAlt.P.MeanPositiveSemidefinite.psd_add {F : Finset X} {k k' : X → X → ℂ} (hk : IsPSD F k) (hk' : IsPSD F k') :
    IsPSD F (fun x y => k x y + k' x y) := by sorry
