-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.actAll_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:07:09.279198+00:00
-- url     : https://prove2.me/submissions/6b7deda7-62f0-43dd-990b-68321946f510

import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
import Theorems.hex_07.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_subAll_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
    (g h : ι → Matrix (Fin n) (Fin n) K) (p : MvPolynomial (ι × Fin n × Fin n) K) :
    actAll lam g (actAll lam h p) = actAll lam (fun τ => g τ * h τ) p := by
  have e1 : ∀ (g : ι → Matrix (Fin n) (Fin n) K) q,
      actAll lam g q = (∏ τ, (g τ).det ^ (lam τ).detShift) • subAll g q := fun _ _ => rfl
  rw [e1, e1, e1, map_smul, subAll_comp, smul_smul]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun τ _ => ?_)
  rw [Matrix.det_mul, mul_zpow]
end Formalism.L2.GlobalTheoryTheory.ColValS
