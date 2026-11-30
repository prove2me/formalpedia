-- Prove2me | solution 1 for GlobalTheory.CuspRep.AlgExpo.chiInf_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:38:49.851082+00:00
-- url     : https://prove2.me/submissions/7abf0f23-2c63-4361-98f3-171adf362c3e

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_d8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgebraicHeckeCharOfWeightOfIntegerExpo
import Theorems.hex_69.hex_89.Thm_GlobalTheory_CuspRep_AlgExpo_dchi_eq_sum
import Theorems.hex_ad.hex_6f.Thm_GlobalTheory_CuspRep_InfType_coord_expU
import Theorems.hex_49.hex_b8.Thm_GlobalTheory_CuspRep_chiInf_expU
import Theorems.hex_c9.hex_d6.Thm_GlobalTheory_CuspRep_expU_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.CuspRep GlobalTheory.CuspRep.InfType
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.AlgExpo
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CuspRep.AlgExpo
theorem _root_.solution (χ : HChar E) (n : (E →+* ℂ) → ℤ) (hn : ∀ τ, expo χ τ = n τ) (u : (Cinf E)ˣ) :
    ((chiInf χ u : ℂˣ) : ℂ) = ∏ φ : E →+* ℂ, coord φ (u : Cinf E) ^ n φ := by
  rw [← expU_log u, chiInf_expU, dchi_eq_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [coord_expU, hn, ← Complex.exp_int_mul]
end GlobalTheory.CuspRep.AlgExpo
