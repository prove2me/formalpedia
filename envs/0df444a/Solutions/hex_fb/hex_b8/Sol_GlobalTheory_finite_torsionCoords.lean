-- Prove2me | solution 1 for GlobalTheory.finite_torsionCoords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:59:52.100301+00:00
-- url     : https://prove2.me/submissions/b8ed12a0-caf1-431c-82d5-6a4f609629ea

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_1f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassCurvePointOfLatticeAddOfGeneric
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_bc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllipticTorsionPointCoordinatesFinite
import Theorems.hex_39.hex_b0.Thm_GlobalTheory_finite_complex_torsion_points

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (n : ℕ), n ≠ 0 → (torsionCoords W n).Finite := by
  intro W _ n hn
  have h := finite_complex_torsion_points W hn
  let fx : W.toAffine.Point → ℂ := fun P => match P with
    | .zero => 0
    | .some x _ _ => x
  let fy : W.toAffine.Point → ℂ := fun P => match P with
    | .zero => 0
    | .some _ y _ => y
  refine ((h.image fx).union (h.image fy)).subset ?_
  rintro z ⟨x, y, hxy, h0, rfl | rfl⟩
  · exact Or.inl ⟨_, h0, rfl⟩
  · exact Or.inr ⟨_, h0, rfl⟩
end GlobalTheory
