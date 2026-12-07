-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.at_infinity_matrix_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:25:42.800545+00:00
-- url     : https://prove2.me/submissions/86f22ccf-28de-4393-8d82-7821299a3c19

import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_MetricDisjointSupportOrthogonal
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_dd.hex_00.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PolynomialFunctionFrameTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Forms NumberField Classical Formalism.UG IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution (γ : GL (Fin (D.R.N 0)) D.host.E) (s : D.what₂.LL →+* ℂ) (τ : D.what₂.Tau) :
    (t2iM γ τ).map s = atInf (embS D s) (γ : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) τ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
