-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.abs_param_sup_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:20:07.897224+00:00
-- url     : https://prove2.me/submissions/f9aed782-c72e-4b1a-a30f-ac13ec84866b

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
import Theorems.hex_95.hex_24.Thm_Formalism_MainNotions_StandardLattice_line_param_apply
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge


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
theorem _root_.solution (D : D7) (ρ : D.what₂.Tau) :
    lamAbs (rowLam D ρ) ≤ vN D ρ 0 + bN D ρ (D.R.m - 1) := by
  have hk := D.R.k_ge
  have hm := D.R.two_le_m
  have hN : 0 < D.R.k - 1 + D.R.m := by omega
  have : Nonempty (Fin (D.R.k - 1 + D.R.m)) := ⟨⟨0, hN⟩⟩
  have hanti := (line_param_strictAnti D ρ).antitone
  have h0 : rowLam D ρ ⟨0, hN⟩ = vN D ρ 0 := by
    rw [line_param_apply]; unfold Formalism.LogVandermondeBounds.StandardLattice.rowPar; rw [if_pos (by show 0 < D.R.k - 1; omega)]
  have h1 : rowLam D ρ ⟨D.R.k - 1 + D.R.m - 1, by omega⟩ = - bN D ρ (D.R.m - 1) := by
    rw [line_param_apply]; unfold Formalism.LogVandermondeBounds.StandardLattice.rowPar
    rw [if_neg (by show ¬ (D.R.k - 1 + D.R.m - 1 < D.R.k - 1); omega)]
    congr 2
    show D.R.k - 1 + D.R.m - 1 - (D.R.k - 1) = D.R.m - 1
    omega
  have hup : ∀ a, rowLam D ρ a ≤ vN D ρ 0 := fun a => h0 ▸ hanti (Fin.mk_le_of_le_val (Nat.zero_le _))
  have hlo : ∀ a, - bN D ρ (D.R.m - 1) ≤ rowLam D ρ a := fun a =>
    h1 ▸ hanti (show a ≤ ⟨D.R.k - 1 + D.R.m - 1, by omega⟩ from Fin.le_def.2 (by have := a.2; show a.val ≤ D.R.k - 1 + D.R.m - 1; omega))
  unfold lamAbs
  refine ciSup_le fun a => ciSup_le fun b => ?_
  rw [abs_le]
  constructor <;> linarith [hup a, hup b, hlo a, hlo b]
end Formalism.MainNotions.StandardLattice
