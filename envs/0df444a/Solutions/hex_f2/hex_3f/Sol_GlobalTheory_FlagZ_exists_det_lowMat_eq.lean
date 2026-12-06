-- Prove2me | solution 1 for GlobalTheory.FlagZ.exists_det_lowMat_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:44:50.121638+00:00
-- url     : https://prove2.me/submissions/999b131b-5fa4-40fb-86ab-787142d6023d

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_2f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersion
import Theorems.hex_31.hex_dd.Thm_GlobalTheory_FlagZ_exists_det_eq_sign_mul_minor
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Minor
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]
end Minor
end GlobalTheory.FlagZ
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.FlagZ
variable {N : ℕ} {A : Type} [CommRing A]
variable {ι κ : Type} (a : κ → ι) (l : κ → Fin (N + 1))
theorem solution (w : ι → Equiv.Perm (Fin N)) (τ : ι) (m : Fin (N + 1)) (e : Fin m → Fin N)
    (he : Function.Injective e) : ∃ (c : Fin (plDim N m + 1)) (ε : ℤˣ),
      ((lowMat a l τ).submatrix e (Fin.castLE m.is_le)).det =
        ((ε : ℤ) : CellRing a l) * plVec (cellGL a l w τ).1 m c := by
  obtain ⟨I, ε, h⟩ := exists_det_eq_sign_mul_minor (cellGL a l w τ).1 m ((w τ).symm ∘ e)
    ((w τ).symm.injective.comp he)
  refine ⟨rowsEquiv N m I, ε, ?_⟩
  rw [plVec_rowsEquiv, ← h]
  congr 1
  refine Matrix.ext fun i j => ?_
  change _ = lowMat a l τ (w τ ((w τ).symm (e i))) _
  rw [Equiv.apply_symm_apply]
  rfl
