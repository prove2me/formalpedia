-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Wt.coeff_sbs_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:20:56.927132+00:00
-- url     : https://prove2.me/submissions/c8d1b296-e8c9-4e48-ac08-b9f612ea42cb

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_bb.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_CoeffScale
import Definitions.hex_f2.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_FinMH
import Definitions.hex_02.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_MemHomogeneousExponentsOneBlock
import Theorems.hex_39.hex_b3.Thm_UpperTheory_V_Z_Sym_Wt_prod_rename_monomial
import Theorems.hex_9f.hex_6a.Thm_UpperTheory_V_Z_Sym_Wt_coeff_glue_prod
import Theorems.hex_e4.hex_ab.Thm_UpperTheory_V_Z_Sym_Wt_sbs_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt
variable {K : Type} [Fintype K] {d : ℕ}
namespace UpperTheory.V.Z.Sym.Wt
theorem _root_.solution (g : K → GL (Fin d) ℂ) (μ ν : K → (Unit × Fin d →₀ ℕ)) :
    coeff (glue μ) (sbs g (monomial (glue ν) 1)) =
      ∏ k, coeff (μ k) (sbs (fun _ : Unit => g k) (monomial (ν k) 1)) := by
  have h : monomial (glue ν) (1 : ℂ) = ∏ k, rename (inB k) (monomial (ν k) 1) := by
    rw [prod_rename_monomial]
    simp
  rw [h, map_prod]
  simp_rw [sbs_rename]
  exact coeff_glue_prod _ _
end UpperTheory.V.Z.Sym.Wt
