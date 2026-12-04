-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.lp_smul_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:31:04.432348+00:00
-- url     : https://prove2.me/submissions/ac50d04b-1f80-4240-8794-cb138b0e05a3

import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfParts
import Definitions.hex_bb.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnkLkLocP
import Definitions.hex_54.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUPt0FOfVals
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
theorem _root_.solution (P : Ideal (𝓞 E)) [P.IsPrime] (A : Matrix (Fin n) (Fin n) E)
    (M N : Submodule (𝓞 E) (Fin n → E)) (h : ∀ m ∈ M, A *ᵥ m ∈ Formalism.HermitianLatticesTheory.localization₂ P N)
    (x : Fin n → E) (hx : x ∈ P • M) : A *ᵥ x ∈ Formalism.HermitianLatticesTheory.localization₂ P (P • N) := by
  refine Submodule.smul_induction_on (p := fun x => A *ᵥ x ∈ Formalism.HermitianLatticesTheory.localization₂ P (P • N)) hx
    (fun p hp m hm => ?_) (fun x y hx hy => ?_)
  · obtain ⟨s, hs, hsm⟩ := h m hm
    refine ⟨s, hs, ?_⟩
    show s • (A *ᵥ (p • m)) ∈ P • N
    rw [Matrix.mulVec_smul, smul_comm]
    exact Submodule.smul_mem_smul hp hsm
  · show A *ᵥ (x + y) ∈ Formalism.HermitianLatticesTheory.localization₂ P (P • N)
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ hx hy
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
