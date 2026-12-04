-- Prove2me | Theorems.hex_19.hex_d0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_invFr_coe
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.invFr_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:50:12.293961+00:00
-- url     : https://prove2.me/theorems/19d080fb-0c74-5389-b230-8b12a002862d
-- title:
--   Trace Integrality: inv Fr coe
-- statement:
--   The Trace Integrality construction uses the inv Fr coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/NfAllSelfEq.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/NfAllSelfEq.lean#L141-L143

import Definitions.hex_90.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CfMemTwId
import Definitions.hex_f9.hex_c3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_NfAllSelfEq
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col Formalism.BasicNotions.SkeletonIndexLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.invFr_coe (v : InfinitePlace D.what₂.LL) (c : (D.mem u).C.cls 0) (τ : D.what₂.Tau) :
    ((invFr CV v c τ : GL (Fin (D.R.N 0)) ℂ) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) ℂ) =
      Matrix.reindex (CV.eQ c τ) (CV.eQ c τ) ((CV.Q c τ).X v)⁻¹ := by sorry
