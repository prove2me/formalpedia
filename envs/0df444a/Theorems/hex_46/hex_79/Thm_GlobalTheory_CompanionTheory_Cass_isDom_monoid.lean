-- Prove2me | Theorems.hex_46.hex_79.Thm_GlobalTheory_CompanionTheory_Cass_isDom_monoid
-- name    : GlobalTheory.CompanionTheory.Cass.isDom_monoid
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:47:03.6518+00:00
-- url     : https://prove2.me/theorems/467932be-5ecb-4e70-afd3-290a57c446c4
-- title:
--   Cass: is Dom monoid
-- statement:
--   The Cass construction uses the is Dom monoid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsDomMonoid.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsDomMonoid.lean#L8-L30

import Mathlib
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_f1.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsDomMonoid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Cass

theorem GlobalTheory.CompanionTheory.Cass.isDom_monoid : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : PositivityTheory.SphericalProduct.CassData G), D.IsDom 1 ∧ ∀ t t' : D.T, D.IsDom t → D.IsDom t' → D.IsDom (t * t') := by sorry
