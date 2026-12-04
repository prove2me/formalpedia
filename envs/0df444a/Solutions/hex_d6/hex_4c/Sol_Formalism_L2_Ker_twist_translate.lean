-- Prove2me | solution 1 for Formalism.L2.Ker.twist_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:58:07.416824+00:00
-- url     : https://prove2.me/submissions/beff44c1-9a45-47a1-9704-22d67b0c2234

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_cc.hex_3d.Thm_Formalism_L2_Ker_sum_reps_shift
import Theorems.hex_4c.hex_ce.Thm_Formalism_L2_Ker_twist_induced_class
import Theorems.hex_94.hex_f9.Thm_Formalism_L2_Ker_xiInd_shift
import Theorems.hex_a0.hex_d7.Thm_Formalism_L2_Ker_twist_expand_lattice
import Theorems.hex_04.hex_b9.Thm_Formalism_L2_Ker_exists_reps_AB
import Theorems.hex_b6.hex_20.Thm_Formalism_L2_Th1_H_Inv_opU_const_mul
import Theorems.hex_26.hex_88.Thm_Formalism_L2_Th1_H_Inv_opU_finset_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Ker
theorem _root_.solution : XiTranslate := by
  intro V _ _ H α A B Λ hyp SX SA SB hSX hSA hSB vol θ hθ Φ hΦ x hx z
  classical
  have hcl := twist_induced_class V H α A B Λ hyp SA SB hSA hSB vol θ hθ
  have hEL := twist_expand_lattice V H α A B Λ hyp
  have hH := hyp.1
  have hA := hyp.2.1
  obtain ⟨S, hS⟩ := exists_reps_AB A B Λ SX SA hSX hSA
  have hΦ' : InvOn A B fun t => Φ (t + x) := by
    intro t ht m hm hmB
    show Φ (t + m + x) = Φ (t + x)
    have : t + m + x = (t + x) + m := by abel
    rw [this]; exact hΦ _ (A.add_mem ht hx) m hm hmB
  rw [hEL S SX SA SB hS hSX hSA hSB vol θ hθ _ hΦ' z]
  have h2 : xiL H α vol SX SA SB Φ θ = fun v => ∑ s ∈ S, (fun w => Φ s * xiInd H α vol B SA SB θ s w) v :=
    funext fun v => hEL S SX SA SB hS hSX hSA hSB vol θ hθ Φ hΦ v
  rw [h2, Inv.opU_finset_sum, Finset.mul_sum]
  have h3 : ∀ s ∈ S, α x * opU H x (fun w => Φ s * xiInd H α vol B SA SB θ s w) z = Φ s * xiInd H α vol B SA SB θ (s - x) z := by
    intro s hs
    rw [Inv.opU_const_mul, mul_left_comm, xiInd_shift H hH α A hA vol B SA SB θ hx (hS.1 s hs) z]
  rw [Finset.sum_congr rfl h3]
  have hg : ∀ s ∈ A, ∀ m ∈ A, m ∈ B → (fun s => Φ (s + x) * xiInd H α vol B SA SB θ s z) (s + m)
      = (fun s => Φ (s + x) * xiInd H α vol B SA SB θ s z) s := by
    intro s hs m hm hmB
    show Φ (s + m + x) * _ = Φ (s + x) * _
    have e' : Φ (s + m + x) = Φ (s + x) := hΦ' s hs m hm hmB
    rw [e', hcl s hs m hm hmB z]
  rw [← sum_reps_shift hS _ hg (A.neg_mem hx)]
  refine Finset.sum_congr rfl fun s _ => ?_
  show Φ (-x + s + x) * xiInd H α vol B SA SB θ (-x + s) z = _
  have e1 : -x + s + x = s := by abel
  have e2 : -x + s = s - x := by abel
  rw [e1, e2]
end Formalism.L2.Ker
