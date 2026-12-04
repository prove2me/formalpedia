-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.elementary_product_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:48:09.91574+00:00
-- url     : https://prove2.me/submissions/19641810-6346-4005-9224-01dc55e13274

import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_ec.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LinearIndependentProdRenameOfCard
import Definitions.hex_db.hex_37.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LocalBasisChangeDecompCompatible
import Theorems.hex_50.hex_59.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_elementary_product_integral
import Theorems.hex_36.hex_f7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_Int_adj
import Theorems.hex_cd.hex_2c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_elim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
variable (O : Subring ℂ) {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
variable {O}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hL : bwD_Loc O) (K : Matrix (Fin r) (Fin r) ℂ) (hK : K ∈ bwA_EO O r) (y : ℂ) (hy : y ∈ O)
    (hdet : K.det * y = 1) : ∃ K' ∈ bwA_EO O r, K * K' = 1 ∧ K' * K = 1 := by
  have hInt : bwD_Int O K := elementary_product_integral K hK
  set K' := y • K.adjugate with hK'
  have h1 : K * K' = 1 := by
    rw [hK', Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, hdet, one_smul]
  have h2 : K' * K = 1 := by
    rw [hK', Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hdet, one_smul]
  have hInt' : bwD_Int O K' := fun a b => by
    rw [hK', Matrix.smul_apply, smul_eq_mul]
    exact O.mul_mem hy (bwD_Int_adj hInt a b)
  refine ⟨K', bwD_elim hL K' hInt' ⟨K, hInt, h1⟩, h1, h2⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
