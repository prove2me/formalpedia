-- Prove2me | solution 2 for GlobalTheory.T.lastThetaChainStep_exponents_and_nonzero_vacuum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:45:46.072862+00:00
-- url     : https://prove2.me/submissions/5d16b42b-1346-4297-8b6d-9cb0a505195e

import Mathlib
import Definitions.hex_77.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastThetaChainStepExponentsAndNonzeroVacuum
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_c0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastThetaChainStepExponentsAndNonzeroVacuumStatement
import Theorems.hex_83.hex_02.Thm_GlobalTheory_LastStepVac_last_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → IsInfFam R.θ → R.chain_ωX → R.chain_vX → ∀ t (k : Fin D.R.m), (k : ℕ) = D.R.m - 1 → IsStepWeil k R.ψ (Yc D (D.R.m - 1)) D.sp.X' (R.ωX t) ∧ IsVacVec R.ψ R.θ (R.MY (D.R.m - 1)) R.MX (R.vX t) := by
  first | exact @GlobalTheory.LastStepVac.last_step | exact GlobalTheory.LastStepVac.last_step | (intros; apply GlobalTheory.LastStepVac.last_step <;> assumption)
end _root_.GlobalTheory.T
