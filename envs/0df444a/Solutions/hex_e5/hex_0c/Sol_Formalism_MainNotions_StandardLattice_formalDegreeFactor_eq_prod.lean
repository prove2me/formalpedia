-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.formalDegreeFactor_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:56:32.963126+00:00
-- url     : https://prove2.me/submissions/0a8ba5a1-c4fd-42fa-9a9f-a8ef13d4f63b

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_9d.hex_cf.Thm_Formalism_MainNotions_StandardLattice_rho_sub_eq_card_opposite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open Formalism.MainNotions.S MeasureTheory
open scoped InnerProductSpace
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {N : ℕ} (s : Fin N → Bool) (lam : Fin N → ℝ) :
    dTau s lam = (∏ a, ∏ b ∈ univ.filter (fun b => a < b ∧ s a = s b),
      (lam a - lam b + ((univ.filter (fun e : Fin N => a < e ∧ e < b ∧ s e ≠ s a)).card : ℝ))) /
      ((∏ i ∈ range (nPlus s), (i.factorial : ℝ)) * ∏ i ∈ range (nMinus s), (i.factorial : ℝ)) := by
  unfold dTau facProd
  congr 1
  refine Finset.prod_congr rfl (fun a _ => Finset.prod_congr rfl (fun b hb => ?_))
  rw [Finset.mem_filter] at hb
  rw [← rho_sub_eq_card_opposite s a b hb.2.1 hb.2.2]
  ring
end Formalism.MainNotions.StandardLattice
