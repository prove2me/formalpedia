-- Prove2me | solution 1 for GlobalTheory.TorCompact.ratOf_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:55:36.890917+00:00
-- url     : https://prove2.me/submissions/e250a6c4-6ab7-4512-80b9-defe01904c46

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_c4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneSmallMultiplesByCocompactSubgroup
import Definitions.hex_a0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAlgebraAdelicLatticeProof
import Definitions.hex_3d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FieldAdelicUnitTranslateBoundedOfSmallMultiples
import Definitions.hex_b7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneBoundedOfUnitBoundedOfAdelicLattice
import Definitions.hex_6d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusCompactQuotientFiniteVolume
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
end GlobalTheory.TorCompact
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
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
theorem solution (P : PPol σ r) (β : Fld P) (hβ : β * star' P β = 1) :
    ratOf P β hβ ∈ ratPts (star' P) (one₁ P) := by
  have hu : Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mkOfMulEqOne β (star' P β) hβ) ∈
      Formalism.UG.UJ (star' P : Fld P →+* Fld P) (one₁ P) :=
    scalar_mem_UJ _ _ (by simpa [mul_comm] using hβ)
  change Subtype.val (ratOf P β hβ) ∈ Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.HFin (AF F) (star' P) (one₁ P)
  rw [Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.HFin, Subgroup.mem_map]
  refine ⟨_, hu, ?_⟩
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  simp [ratOf, torOf, Formalism.UG.bc, Matrix.GeneralLinearGroup.scalar, Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR]
