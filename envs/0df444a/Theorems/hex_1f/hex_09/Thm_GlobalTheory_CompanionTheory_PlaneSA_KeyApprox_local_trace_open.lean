-- Prove2me | Theorems.hex_1f.hex_09.Thm_GlobalTheory_CompanionTheory_PlaneSA_KeyApprox_local_trace_open
-- name    : GlobalTheory.CompanionTheory.PlaneSA.KeyApprox.local_trace_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:15:57.359566+00:00
-- url     : https://prove2.me/theorems/1f09fb47-86f7-5e9a-8f36-f6f487281fc8
-- title:
--   Key Approx: local trace open
-- statement:
--   The Key Approx construction uses the local trace open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionConjugateApproximation.lean#L62-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionConjugateApproximation.lean#L62-L89

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_b4.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhoodStatement
import Definitions.hex_c4.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRamifiedPlacesFiniteStatement
import Definitions.hex_48.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIntegralTraceAlmostAllStatement
import Definitions.hex_aa.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRegularDenseStatement
import Definitions.hex_b7.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionTraceOpenStatement
import Definitions.hex_d2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSquareRootsNearOneStatement
import Definitions.hex_f2.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegralStatement
import Definitions.hex_cd.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionAnisotropicTraceStatement
import Definitions.hex_fd.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HassePrincipleNormTraceStatement
import Definitions.hex_df.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjugateStatement
import Definitions.hex_83.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionLocalUnitsStatement
import Definitions.hex_ec.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionConjugateApproximation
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.KeyApprox
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.PlaneSA.KeyApprox.local_trace_open (u : Pl F) (d β : F) (hd : d ≠ 0) (hβ : β ≠ 0) (c : Q d β (Kp u)) (hc : qn c = 1)
    (W : Set (Q d β (Kp u))) (hW : W ∈ 𝓝 c) :
    ∃ O : Set (Kp u), IsOpen O ∧ O.Nonempty ∧ ∀ x ∈ O, x ^ 2 ≠ 4 ∧ ∃ b ∈ W, qn b = 1 ∧ 2 * b.re = x := by sorry
