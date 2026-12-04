-- Prove2me | Theorems.hex_3f.hex_97.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_geometry_assembly_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.geometry_assembly_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:07:19.892596+00:00
-- url     : https://prove2.me/theorems/3f9775fd-6845-5c10-881f-27543ccf3242
-- title:
--   Geom: geometry assembly holds
-- statement:
--   The Geom construction uses the geometry assembly holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomAssemble.lean#L48-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomAssemble.lean#L48-L87

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_bd.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAssemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords
open scoped ComplexConjugate Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.geometry_assembly_holds : GeomAssemble := by sorry
