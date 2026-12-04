-- Prove2me | Theorems.hex_2c.hex_e3.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_mem_goodAlg
-- name    : Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.mem_goodAlg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:18:48.841101+00:00
-- url     : https://prove2.me/theorems/2ce3ff77-f2ab-5b26-b198-118217204e7a
-- title:
--   Parameter Family Algebra: mem good Alg
-- statement:
--   The Parameter Family Algebra construction uses the mem good Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParFamIntegrable.lean#L181-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParFamIntegrable.lean#L181-L182

import Definitions.hex_75.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameTransport
import Definitions.hex_70.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParFamIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
variable {k ρ : ℕ} {z z' : Fin (2 * ρ + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] {π : Q.Mx k ρ → (Wp →L[ℂ] Wp)}
  {π' : Q.Mx k ρ → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.mem_goodAlg {x : Q.Pr (Q.RadSp k ρ z z' π π')} :
    x ∈ goodAlg z z' π π' ↔ Good z z' π π' x.1 ∧ Good z z' π π' x.2.unop := by sorry
