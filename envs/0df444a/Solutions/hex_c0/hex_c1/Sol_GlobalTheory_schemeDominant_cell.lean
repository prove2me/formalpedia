-- Prove2me | solution 1 for GlobalTheory.schemeDominant_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:22:03.213575+00:00
-- url     : https://prove2.me/submissions/7a99d1c1-d9ea-4a5a-bd37-fb1710c13936

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_70.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLuDecompositionExists
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersionStatement
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Theorems.hex_4e.hex_00.Thm_GlobalTheory_exists_generic_comp_orbit_eq_comp_cell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι)
    (l : κ → Fin (N + 1)) (w : ι → Equiv.Perm (Fin N)) : IsSchemeTheoreticallyDominant (cell a l w) := by
  obtain ⟨s, hs⟩ := exists_generic_comp_orbit_eq_comp_cell a l w
  have : IsSchemeTheoreticallyDominant (spMap (algebraMap (GLRing ι N) (FractionRing (GLRing ι N)))) :=
    (schemeDominant_specMap_iff (CommRingCat.ofHom _)).2 (IsFractionRing.injective _ _)
  have : IsSchemeTheoreticallyDominant (s ≫ cell a l w) :=
    ⟨by rw [← hs, ker_comp_of_schemeDominant, Scheme.Hom.ker_eq_bot]⟩
  exact schemeDominant_of_comp s _
end GlobalTheory
