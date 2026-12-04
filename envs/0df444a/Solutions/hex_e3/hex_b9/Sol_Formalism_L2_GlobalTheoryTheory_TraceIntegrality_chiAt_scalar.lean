-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.chiAt_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:46:31.506992+00:00
-- url     : https://prove2.me/submissions/9bc8b6b4-9cdb-47ba-a28c-8a89ce93f5c7

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Theorems.hex_01.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rhoK_single_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (lam : ι → DomWeight n) (τ : ι) (t : Kˣ) :
    chiAt K lam τ (brpSc K t) = (t : K) ^ (wsum (lam τ) * (Module.finrank K (VV K lam) : ℤ)) := by
  show LinearMap.det (rhoK lam (Pi.mulSingle τ (brpSc K t))) = _
  rw [rhoK_single_scalar, LinearMap.det_smul, map_one, mul_one, ← zpow_natCast, ← zpow_mul]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
