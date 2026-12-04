-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.invFr_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:02:16.472759+00:00
-- url     : https://prove2.me/submissions/bac94e77-9c0b-49c0-a151-7635f5feeb77

import Mathlib
import Definitions.hex_88.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColFin
import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.REAL (fockF)
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u) (hTV : TSpan D.what₂.LL ((D.fm u).lam 0) = VV D.what₂.LL ((D.fm u).lam 0))
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (v : InfinitePlace D.what₂.LL) (c : (D.mem u).C.cls 0) (τ : D.what₂.Tau) :
    (invFr CV v c τ : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) ℂ).det = (((CV.Q c τ).X v)⁻¹).det := by
  show ((Matrix.reindex (CV.eQ c τ) (CV.eQ c τ)) ((CV.Q c τ).X v)⁻¹).det = _
  exact Matrix.det_reindex_self _ _
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
