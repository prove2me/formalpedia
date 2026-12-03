-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.TopLower.i5_of_hasRef_of_fibreInput
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:02:14.247152+00:00
-- url     : https://prove2.me/submissions/ef176182-85b2-469c-aedb-e6db4d3e75b0

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_ed.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RefLowerOfFibreInputStatement
import Definitions.hex_66.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfReferenceStatement
import Definitions.hex_3c.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfFibreInput
import Theorems.hex_d1.hex_56.Thm_GlobalTheory_T_ref_lower_of_fibre_input
import Theorems.hex_33.hex_a1.Thm_GlobalTheory_T_tower_i5_of_reference


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.TopLower
namespace GlobalTheory.CompanionTheory.Ar.Ht.TopLower
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (j k : ℕ) (T : RootTower Ψ (j + 1 + (k + 1)))
    (II : IntersectionSystem) (R : T.Comp → RootModel Ψ (j + 1 + (k + 1))), IsIntersectionSystem II → HasRef T R →
    (∀ c, AmpleQ (R c).y (R c).A.a ∧ FlatUnit (R c) ∧ FibreInput (R c)) → T.I5 II := by
  intro Ψ _ _ j k T II R hII hR h
  exact GlobalTheory.T.tower_i5_of_reference Ψ _ T II R hII hR fun c =>
    GlobalTheory.T.ref_lower_of_fibre_input Ψ j k (R c) (h c).1 (h c).2.1 (h c).2.2
end GlobalTheory.CompanionTheory.Ar.Ht.TopLower
