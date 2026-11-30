-- Prove2me | solution 1 for GlobalTheory.T.quaternion_norm_one_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:27:42.120476+00:00
-- url     : https://prove2.me/submissions/70386089-4dc1-419c-b5b5-f8e1579e1cae

import Mathlib
import Definitions.hex_72.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjugate
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_df.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjugateStatement
import Theorems.hex_e1.hex_5a.Thm_GlobalTheory_CompanionTheory_PlaneSA_ConjQ_conj_of_same_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F K : Type} [Field F] [Field K] [Algebra F K] (d β : F), (2 : K) ≠ 0 → d ≠ 0 → β ≠ 0 →
  ∀ x b : Q d β K, qn x = 1 → qn b = 1 → x.re = b.re → x.re ^ 2 ≠ 1 →
    ∃ y : (Q d β K)ˣ, (y : Q d β K) * x * ((y⁻¹ : (Q d β K)ˣ) : Q d β K) = b := by
  first | exact @GlobalTheory.CompanionTheory.PlaneSA.ConjQ.conj_of_same_re | exact GlobalTheory.CompanionTheory.PlaneSA.ConjQ.conj_of_same_re | (intros; apply GlobalTheory.CompanionTheory.PlaneSA.ConjQ.conj_of_same_re <;> assumption)
end _root_.GlobalTheory.T
