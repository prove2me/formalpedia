-- Prove2me | solution 1 for GlobalTheory.T.det_one_unitary_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:48:11.64602+00:00
-- url     : https://prove2.me/submissions/d7f89ed5-d0ef-41a0-bf9b-2e021959cec3

import Mathlib
import Definitions.hex_92.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneUnitaryClosed
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_ba.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneUnitaryClosedStatement
import Theorems.hex_cf.hex_bc.Thm_GlobalTheory_CompanionTheory_SaGen_isClosed_det_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ {M : ℕ} (J : Matrix (Fin M) (Fin M) E) {K : Type} [NontriviallyNormedField K] [Algebra F K], IsClosed {x : HA K σ J | ((HA.mat K σ J x).1 : Matrix (Fin M) (Fin M) (K ⊗[F] E)).det = 1} := by
  first | exact @GlobalTheory.CompanionTheory.SaGen.isClosed_det_eq_one | exact GlobalTheory.CompanionTheory.SaGen.isClosed_det_eq_one | (intros; apply GlobalTheory.CompanionTheory.SaGen.isClosed_det_eq_one <;> assumption)
end _root_.GlobalTheory.T
