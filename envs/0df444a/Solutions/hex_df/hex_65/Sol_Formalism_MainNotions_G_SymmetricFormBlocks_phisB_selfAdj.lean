-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.phisB_selfAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:25:33.254396+00:00
-- url     : https://prove2.me/submissions/cb1155b4-8d44-409a-9f8c-0b171e010f52

import Definitions.hex_86.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiAddLeft
import Definitions.hex_56.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfLatticeInclusion
import Definitions.hex_ea.hex_08.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamDeg
import Definitions.hex_31.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBSelfAdj
import Theorems.hex_1f.hex_2d.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_foldr_selfAdj
import Theorems.hex_27.hex_20.Thm_Formalism_GM_GammaExpansion_fock_comm
import Theorems.hex_5c.hex_17.Thm_Formalism_GM_GammaExpansion_fock_phi_symm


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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (hT : RestTieComm) (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)
    (hG : G.BlockOK) (j : Fin G.T.t → ℕ) (jp : ℕ) (u v : MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p]) :
    Formalism.GM.M.fockK (phisB p (r := r) G j jp u) v = Formalism.GM.M.fockK (phisB p (r := r) G j jp v) u := by
  have hfk : ∀ F G : MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p],
      Formalism.GM.M.fockK F G = Formalism.GM.M.fock p F G := fun F G => rfl
  unfold phisB
  rw [hfk, hfk]
  refine foldr_selfAdj (fun a b => Formalism.GM.M.fock p a b) (fun a b => by apply Formalism.GM.GammaExpansion.fock_comm) _ _
    (fun i _ a b => by apply Formalism.GM.GammaExpansion.fock_phi_symm) ?_ u v
  refine (List.nodup_finRange G.T.t).pairwise_of_forall_ne fun i _ i' _ hii' x => ?_
  exact hT p N r G hG j jp i i' hii' x
end Formalism.MainNotions.G.SymmetricFormBlocks
