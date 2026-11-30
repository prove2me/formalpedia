-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.mass_eq_mass_mul_ratio_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:18:27.812032+00:00
-- url     : https://prove2.me/submissions/79af53ea-c44e-4b78-b35f-e708c9a83f8c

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
import Theorems.hex_80.hex_5f.Thm_Formalism_MainNotions_StandardLattice_rank_eq_sum
import Theorems.hex_eb.hex_e6.Thm_Formalism_MainNotions_StandardLattice_mass_telescope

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
theorem _root_.solution (D : D7) (h2b : MassRatio₂ D) (hv : 0 < D.host.v) :
    massI D D.R.r = massI D D.R.k * ∏ M ∈ Ico (D.R.k + 1) (D.R.k - 1 + D.R.m + 1), ratioH D M := by
  have hr := rank_eq_sum D
  have hm := D.R.two_le_m
  have hk : 2 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have := mass_telescope D h2b hv D.R.k hk (D.R.m - 1)
  rw [show D.R.k + (D.R.m - 1) = D.R.k - 1 + D.R.m by omega] at this
  rw [hr]
  exact this
end Formalism.MainNotions.StandardLattice
