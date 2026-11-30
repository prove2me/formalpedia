-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellOff.mem_relParab_of_antidiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:22:59.331012+00:00
-- url     : https://prove2.me/submissions/6a3706db-bcc4-4aa1-a076-1d18e13b7dd7

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_24.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarUniformizer
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix GlobalTheory.CellScalarTwo
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellOff
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b : ℕ}
namespace GlobalTheory.CompanionTheory.CellOff
theorem _root_.solution (B : SizeMatrix (Two (Fin a) (Fin b)) (Two (Fin a) (Fin b)))
    (g : ∀ j, (Σ i, Fin (B.1 i j)) ≃ Two (Fin a) (Fin b) j)
    (h₀ : B.1 false false = 0) (h₁ : B.1 true true = 0) (x : Levi k (Two (Fin a) (Fin b))) :
    x ∈ relParab k g := by
  have key : ∀ (j : Bool) (t : Two (Fin a) (Fin b) j), GlobalTheory.SmGL.blk (g j) t = !j := by
    intro j t
    show ((g j).symm t).1 = !j
    generalize (g j).symm t = u
    obtain ⟨i, q⟩ := u
    cases i <;> cases j
    · exact absurd q.isLt (by omega)
    · rfl
    · rfl
    · exact absurd q.isLt (by omega)
  show x ∈ Subgroup.pi Set.univ fun j => GlobalTheory.SmGL.parab k (g j)
  rw [Subgroup.mem_pi]
  intro j _
  show Matrix.BlockTriangular ((x j : GL _ k) : Matrix _ _ k) (GlobalTheory.SmGL.blk (g j))
  intro r s hrs
  rw [key, key] at hrs
  exact absurd hrs (lt_irrefl _)
end GlobalTheory.CompanionTheory.CellOff
