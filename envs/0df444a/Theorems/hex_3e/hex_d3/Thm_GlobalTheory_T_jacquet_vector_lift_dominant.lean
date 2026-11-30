-- Prove2me | Theorems.hex_3e.hex_d3.Thm_GlobalTheory_T_jacquet_vector_lift_dominant
-- name    : GlobalTheory.T.jacquet_vector_lift_dominant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:21:43.06894+00:00
-- url     : https://prove2.me/theorems/3ed3c92b-bf34-529e-b561-dd1010be2c42
-- title:
--   T: jacquet vector lift dominant
-- statement:
--   The T construction uses the jacquet vector lift dominant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetVectorLiftDominantStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetVectorLiftDominantStatement.lean#L6-L7

import Mathlib
import Definitions.hex_17.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetVectorLiftDominant
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_f8.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetVectorLiftDominantStatement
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

theorem GlobalTheory.T.jacquet_vector_lift_dominant : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : PositivityTheory.SphericalProduct.CassData G), ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), IsSmooth π → ∀ t : D.T, D.IsStrDom t → ∀ w ∈ fixed (D.piN π) D.JT, ∃ j : ℕ, ∃ v : fixed π D.J, D.proj π (v : V) = D.piN π (t ^ j) w := by sorry
