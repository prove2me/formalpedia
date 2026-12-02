-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.bejj_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:19:35.797155+00:00
-- url     : https://prove2.me/submissions/3c7b1993-4d74-4f18-8d74-b18246bbe1b0

import Definitions.hex_e5.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PlusAWICondition
import Definitions.hex_f2.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestPlusOf
import Definitions.hex_d6.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BejjSmulLeft
import Theorems.hex_1d.hex_86.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_gc_bdd_gen
import Theorems.hex_f8.hex_98.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_bejj_smul_left
import Theorems.hex_9d.hex_40.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_bejj_sum_left
import Theorems.hex_de.hex_4b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_exists_fd_Ljj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.GM.ProjS
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (j : Fin G.T.t → ℕ) (jp : ℕ) (D : ℤ) :
    BddAbove {n | ∃ x y : Fin n → MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p],
      (∀ i, x i ∈ Ljj p (r := r) G j jp) ∧ (∀ i, y i ∈ Ljj p (r := r) G j jp) ∧
      ∀ i k, bejj p (r := r) G j jp (x i) (y k) = if i = k then (p : ℚ_[p]) ^ D else 0} := by
  obtain ⟨W, hW, hLW⟩ := exists_fd_Ljj p (r := r) G j jp
  haveI := hW
  exact gc_bdd_gen p (bejj p (r := r) G j jp) (bejj_smul_left p G j jp)
    (fun n s f v => bejj_sum_left p G j jp s f v) (Ljj p (r := r) G j jp) W hLW D
end Formalism.MainNotions.G.SymmetricFormBlocks
