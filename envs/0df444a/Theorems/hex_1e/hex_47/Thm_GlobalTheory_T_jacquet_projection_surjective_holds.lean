-- Prove2me | Theorems.hex_1e.hex_47.Thm_GlobalTheory_T_jacquet_projection_surjective_holds
-- name    : GlobalTheory.T.jacquet_projection_surjective_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:35:36.011412+00:00
-- url     : https://prove2.me/theorems/1e4736ce-2a55-502d-8542-5c8f22040c1b
-- title:
--   T: jacquet projection surjective holds
-- statement:
--   The T construction uses the jacquet projection surjective holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetProjectionSurjectiveHoldsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetProjectionSurjectiveHoldsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e2.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetProjectionSurjectiveHolds
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_d7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetProjectionSurjectiveHoldsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacquet_projection_surjective_holds : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : PositivityTheory.SphericalProduct.CassData G), ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), IsAdmissible π → ∀ t : D.T, D.IsStrDom t → ∀ U : Module.End ℂ (fixed π D.J), PositivityTheory.Lbc.IsHeckeOpG π D.J (t : G) U → ∀ w ∈ fixed (D.piN π) D.JT, ∃ v : fixed π D.J, D.proj π (v : V) = w := by sorry
