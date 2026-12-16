-- Prove2me | Theorems.hex_24.hex_e0.Thm_GlobalTheory_T_rationalIsometry_orthonormal_matrix_unitary
-- name    : GlobalTheory.T.rationalIsometry_orthonormal_matrix_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T21:06:16.312346+00:00
-- url     : https://prove2.me/theorems/24e0ad57-f81e-50fb-ae87-fc1258682a85
-- title:
--   T: rational Isometry orthonormal matrix unitary
-- statement:
--   The T construction uses the rational Isometry orthonormal matrix unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RationalIsometryOrthonormalMatrixUnitaryStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RationalIsometryOrthonormalMatrixUnitaryStatement.lean#L7-L8

import Mathlib
import Definitions.hex_aa.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalIsometryOrthonormalMatrixUnitary
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalIsometryOrthonormalMatrixUnitaryStatement
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rationalIsometry_orthonormal_matrix_unitary : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ i (hi : i ≤ D.R.m), ∀ γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi), (LinearMap.toMatrix' ((toStdCo (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D i hi) (A.crd i hi)).trans (stdG (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D i hi) γ)).toLinearMap) * star (LinearMap.toMatrix' ((toStdCo (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D i hi) (A.crd i hi)).trans (stdG (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D i hi) γ)).toLinearMap) = 1) := by sorry
