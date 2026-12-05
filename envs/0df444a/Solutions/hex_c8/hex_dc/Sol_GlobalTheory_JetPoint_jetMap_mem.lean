-- Prove2me | solution 1 for GlobalTheory.JetPoint.jetMap_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:46:46.973903+00:00
-- url     : https://prove2.me/submissions/0c23202b-5f6b-4c63-91cc-6e178b906939

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_0a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RenameMemDualWeyl
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_7a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDenOfValLeOne
import Definitions.hex_7e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValDetLe
import Definitions.hex_7c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemExtLatOfMemLocP
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Theorems.hex_f2.hex_6f.Thm_GlobalTheory_JetPoint_constr_monomial
import Theorems.hex_c9.hex_ed.Thm_GlobalTheory_JetPoint_jetMap_eq_sum
import Theorems.hex_88.hex_83.Thm_GlobalTheory_JetPoint_jetMap_ptTable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.JetPoint
variable {K L : Type} [Field K] [Field L] {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.JetPoint
theorem _root_.solution [Infinite K] (hab : a ≤ b) (n : ι → ℕ) (P : Pol K ι a) (U : Submodule K (Pol K ι b))
    (h : ∀ ap : ι → Matrix (Fin a) (Fin b) K, substAdj hab ap (sharp n P) ∈ U) (J : (DVar ι a b →₀ ℕ) → K) :
    jetMap J n P ∈ U := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  set Q := subD K ι a b (sharp n P) with hQ
  have h0 : (∑ μ ∈ Q.support, monomial (expR μ) (φ (monomial (expL μ) (Q.coeff μ))) :
      MvPolynomial (DVar ι a b) K) = 0 := by
    refine MvPolynomial.funext fun x => ?_
    have h1 := hφ _ (h fun τ => Matrix.of fun α β => x (τ, β, α))
    rw [← jetMap_ptTable, jetMap_eq_sum, map_sum] at h1
    rw [map_zero, map_sum, ← h1]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [eval_monomial, map_smul, smul_eq_mul, mul_comm]
    rfl
  have h2 := congrArg ((basisMonomials (DVar ι a b) K).constr K J) h0
  rw [map_zero, map_sum] at h2
  rw [jetMap_eq_sum, map_sum, ← h2]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [constr_monomial, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
end GlobalTheory.JetPoint
