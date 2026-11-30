-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.rVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:09:57.885091+00:00
-- url     : https://prove2.me/submissions/66cb64e5-cc1c-4fee-92d5-07cf8f03816a

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Theorems.hex_aa.hex_ea.Thm_Formalism_WindowSums_valProd_of
import Theorems.hex_11.hex_dd.Thm_Formalism_WindowSums_valuation_zpow_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatRVal := by
  intro ℓ _ w m hm h2 hw U i
  have key := (Formalism.WindowSums.valProd_of Formalism.WindowSums.valuation_zpow_sub_one ℓ w m hm h2 hw).2
    ((U.erase i).map ⟨fun a => a - i, sub_left_injective⟩) (by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro a ha h0
      exact (Finset.mem_erase.1 ha).1 (by omega))
  have hev : (Rpoly ℓ w U i).eval 1 =
      ∏ a ∈ U.erase i, (1 - ((w ^ (-(a - i)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) := by
    unfold Rpoly
    rw [eval_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [neg_sub]
  rw [Finset.prod_map, Finset.sum_map, Finset.card_map] at key
  simp only [Function.Embedding.coeFn_mk] at key
  rw [hev]
  refine ⟨key.1, ?_⟩
  rw [key.2]
  unfold rI
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
