-- Prove2me | Theorems.hex_11.hex_77.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_bcFun_bc
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.bcFun_bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:04:20.661235+00:00
-- url     : https://prove2.me/theorems/117769a1-c9c8-50c6-ab88-1c3de7fb19e0
-- title:
--   Trace Integrality: bc Fun bc
-- statement:
--   The Trace Integrality construction uses the bc Fun bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BcBasisApply.lean#L51-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BcBasisApply.lean#L51-L63

import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_a2.hex_53.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BcBasisApply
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
open Module NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.bcFun_bc (c : (D.mem u).C.cls 0) (τ : D.what₂.Tau) (y z : (D.sp.X 0).V) :
    bcFun CV c τ y (CV.bc c τ z) = CV.rho τ ((D.sp.X 0).hT y z) := by sorry
