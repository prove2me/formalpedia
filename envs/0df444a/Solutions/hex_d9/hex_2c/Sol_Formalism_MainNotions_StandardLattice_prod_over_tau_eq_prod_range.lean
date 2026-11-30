-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.prod_over_tau_eq_prod_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:15:52.611069+00:00
-- url     : https://prove2.me/submissions/9d83af5c-c8b7-47db-84f5-4301880b595b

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
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (F : D.what₂.Tau → ℝ) : ∏ ρ, F ρ = ∏ n ∈ range D.R.f, F (tauOf D n) := by
  rw [← Fin.prod_univ_eq_prod_range (fun n => F (tauOf D n))]
  refine Fintype.prod_equiv (Fintype.equivFinOfCardEq D.what₂.card_Tau) _ _ (fun ρ => ?_)
  show F ρ = F (tauOf D (Fintype.equivFinOfCardEq D.what₂.card_Tau ρ))
  congr 1
  unfold tauOf
  rw [eq_comm, Equiv.symm_apply_eq]
  apply Fin.ext
  exact Nat.mod_eq_of_lt (Fin.isLt _)
end Formalism.MainNotions.StandardLattice
