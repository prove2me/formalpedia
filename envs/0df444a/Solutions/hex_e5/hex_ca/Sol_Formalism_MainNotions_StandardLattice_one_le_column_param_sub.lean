-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.one_le_column_param_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:07:14.945055+00:00
-- url     : https://prove2.me/submissions/ec4aae3f-ebd8-46d4-995e-295199db5975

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
import Theorems.hex_c3.hex_64.Thm_Formalism_MainNotions_StandardLattice_column_param_strictAnti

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
theorem _root_.solution (D : D7) (u : D.what₂.Word) (ρ : D.what₂.Tau) (a b : Fin D.R.k) (hab : a < b) :
    1 ≤ uColR D u ρ a - uColR D u ρ b := by
  have h := column_param_strictAnti D u ρ hab
  obtain ⟨z, hz⟩ := (D.hcW u ρ).u_half a
  obtain ⟨z', hz'⟩ := (D.hcW u ρ).u_half b
  unfold uColR at h ⊢
  rw [hz, hz'] at h ⊢
  push_cast at h ⊢
  have h1 : (z' : ℝ) < z := by linarith
  have h2 : z' < z := by exact_mod_cast h1
  have h3 : (z' : ℝ) + 1 ≤ z := by exact_mod_cast h2
  linarith
end Formalism.MainNotions.StandardLattice
