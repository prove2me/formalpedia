-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.line_param_harish_chandra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:16:30.146302+00:00
-- url     : https://prove2.me/submissions/3e8d5e9f-61d0-4a52-b933-768eb50b84fe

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
import Theorems.hex_52.hex_54.Thm_Formalism_MainNotions_StandardLattice_line_param_strictAnti
import Theorems.hex_7c.hex_f3.Thm_Formalism_MainNotions_StandardLattice_strictAnti_comp_finCast
import Theorems.hex_75.hex_02.Thm_Formalism_MainNotions_StandardLattice_param_vector_eq_line_param
import Theorems.hex_50.hex_ac.Thm_Formalism_BasicNotions_Ranks_rS_two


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
theorem _root_.solution (D : D7) (ρ : D.what₂.Tau) : Formalism.QuantumDeterminants.IsHCParam (lamSH D.R (D.hc ρ)) := by
  rw [param_vector_eq_line_param]
  refine ⟨strictAnti_comp_finCast _ _ (line_param_strictAnti D ρ), fun a => ?_⟩
  obtain ⟨c, hc⟩ := D.R.m_even
  obtain ⟨c', hc'⟩ := D.R.k_even
  have hrS := D.R.rS_two
  have hN : (((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) - 1) / 2 = ((D.R.rS + c' : ℕ) : ℝ) := by
    rw [hc']; push_cast; ring
  rw [hN]
  have hz : ∃ z : ℤ, rowLam D ρ (Fin.cast (rank_dimension_identity D.R) a) = (z : ℝ) := by
    generalize Fin.cast (rank_dimension_identity D.R) a = b
    induction b using Fin.addCases with
    | left i =>
      obtain ⟨z, hz⟩ := (D.hc ρ).v_int i
      refine ⟨z, ?_⟩
      unfold rowLam
      rw [Fin.append_left, hz]; push_cast; rfl
    | right j =>
      obtain ⟨z, hz⟩ := (D.hc ρ).b_int j
      refine ⟨-z, ?_⟩
      unfold rowLam
      rw [Fin.append_right, hz]; push_cast; rfl
  obtain ⟨z, hz⟩ := hz
  exact ⟨z - ((D.R.rS + c' : ℕ) : ℤ), by show rowLam D ρ (Fin.cast (rank_dimension_identity D.R) a) - _ = _; rw [hz]; push_cast; ring⟩
end Formalism.MainNotions.StandardLattice
