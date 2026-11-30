-- Prove2me | Theorems.hex_2e.hex_4e.Thm_GlobalTheory_PlaceRestrict_val_aeval_congr
-- name    : GlobalTheory.PlaceRestrict.val_aeval_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:06:19.12649+00:00
-- url     : https://prove2.me/theorems/2e4ef9b8-6921-4e32-b8a5-14f33ddb1e2b
-- title:
--   Place Restrict: val aeval congr
-- statement:
--   The Place Restrict construction uses the val aeval congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AlgebraicCurves/PlacesRestrictInjective.lean#L41-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AlgebraicCurves/PlacesRestrictInjective.lean#L41-L60

import Mathlib
import Definitions.hex_9e.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ValuationResidueLemmas
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_6f.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HPlaces
import Definitions.hex_60.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_WeakApprox
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AlgebraicCurves_PlacesRestrictInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.T0 IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaceRestrict
open ReciprocityTheory.ChartRestriction.G.T0.ValuationResidueLemmas

theorem GlobalTheory.PlaceRestrict.val_aeval_congr {Ω U σ : Type} [Field Ω] [Field U] [Algebra Ω U]
    (w w' : AddValuation U (WithTop ℤ)) (t : σ → U) (ht : ∀ s, t s ∈ vRing w)
    (hind : letI := ReciprocityTheory.MultiplicativeHeights.residueAlgebra (vRing w) (algebraMap Ω U)
      AlgebraicIndependent (ResidueField ((vRing w).comap (algebraMap Ω U)))
        (fun s => residue (vRing w) ⟨t s, ht s⟩))
    (ht' : ∀ s, t s ∈ vRing w')
    (hind' : letI := ReciprocityTheory.MultiplicativeHeights.residueAlgebra (vRing w') (algebraMap Ω U)
      AlgebraicIndependent (ResidueField ((vRing w').comap (algebraMap Ω U)))
        (fun s => residue (vRing w') ⟨t s, ht' s⟩))
    (hres : ∀ x : Ω, w (algebraMap Ω U x) = w' (algebraMap Ω U x))
    (P : MvPolynomial σ Ω) : w (MvPolynomial.aeval t P) = w' (MvPolynomial.aeval t P) := by sorry
