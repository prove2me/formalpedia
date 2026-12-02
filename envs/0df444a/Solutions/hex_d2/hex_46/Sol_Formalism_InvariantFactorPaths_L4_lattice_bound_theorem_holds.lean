-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.lattice_bound_theorem_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:20.969511+00:00
-- url     : https://prove2.me/submissions/282d1738-e97a-4713-b5ed-d0917b19a115

import Definitions.hex_58.hex_b2.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementG
import Definitions.hex_9a.hex_58.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementF
import Definitions.hex_40.hex_0d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_MulEarlyModP
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_ee.hex_27.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_FinalM
import Definitions.hex_1e.hex_03.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundUnconditionalOfSat
import Theorems.hex_20.hex_8e.Thm_Formalism_InvariantFactorPaths_L4_grid_le
import Theorems.hex_b5.hex_c9.Thm_Formalism_InvariantFactorPaths_L4_takeD_vec_last
import Theorems.hex_79.hex_bf.Thm_Formalism_InvariantFactorPaths_L4_takeD_total_le
import Theorems.hex_dc.hex_ba.Thm_Formalism_InvariantFactorPaths_L4_pos_num
import Theorems.hex_e3.hex_cc.Thm_Formalism_InvariantFactorPaths_L4_gram_bound_at_exponent_holds
import Theorems.hex_f0.hex_b7.Thm_Formalism_InvariantFactorPaths_PW_Top_lattice_theorem_height_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW MvPolynomial Finset
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution : TheoremML := by
  obtain ⟨C₀, hC₀, hM⟩ := Formalism.InvariantFactorPaths.PW.Top.lattice_theorem_height_bound
  refine ⟨C₀, hC₀, ?_⟩
  intro p _ N r _ _ LL T a E κ Yl n₀ dd ρ hp hr hρ hadm hE hY hS hdeg hz hκ hineq hL
  refine hM p N r LL T a E κ Yl n₀ dd ρ hp hr hρ hadm hE hY hS hdeg hz hκ hineq ?_
  intro n hn i
  exact gram_bound_at_exponent_holds p (T.pos i) r _ T.J (T.thrUpTo i) ρ a κ hr hρ (takeD_vec_last LL T hadm n i)
    (takeD_total_le LL T hadm a Yl n₀ dd hS hdeg n (grid_le T Yl n₀ dd n hn) i)
    ((pos_num LL T hadm p a r i).trans hκ) (hL n hn i)
end Formalism.InvariantFactorPaths.L4
