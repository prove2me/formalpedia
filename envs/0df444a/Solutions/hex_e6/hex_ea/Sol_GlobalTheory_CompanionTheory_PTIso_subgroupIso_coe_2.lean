-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PTIso.subgroupIso_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:32:14.191006+00:00
-- url     : https://prove2.me/submissions/ac317e57-edb3-4657-80b6-3f9e0927aa25

import Mathlib
import Definitions.hex_43.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GelfandSpectralNormalisation_NormalisedInvariants_PTConclAt
import Definitions.hex_03.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NineTermExactIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Published GlobalTheory.Published.PoitouTate PositivityTheory.PoitouTateConclusion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PTIso
theorem solution {A B : Type} [Group A] [TopologicalSpace A] [Group B]
    [TopologicalSpace B] (Φ : A ≃ₜ* B) (H : Subgroup A) (K : Subgroup B)
    (h : ∀ a, a ∈ H ↔ Φ a ∈ K) (a : H) : ((subgroupIso Φ H K h a : K) : B) = Φ a := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
