-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.weylLawStatement_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:52:18.287133+00:00
-- url     : https://prove2.me/submissions/eff80f86-13e2-4d65-b1ac-b5f56df8516c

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
import Theorems.hex_0d.hex_76.Thm_Formalism_MainNotions_StandardLattice_weylLawBounds_all
import Theorems.hex_37.hex_b1.Thm_Formalism_MainNotions_StandardLattice_mass_pos_alt
import Theorems.hex_8c.hex_38.Thm_Formalism_MainNotions_StandardLattice_weylLaw_eventually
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
theorem _root_.solution (eps C0 C3 : ℝ) (h1 : 0 < eps) (h2 : eps < 1 / 52) (hC3 : 0 ≤ C3) :
    ∃ C : ℝ, ∀ (D : D7) (sc : Scale), sc.eps = eps → GGFromIrreducibility D sc C3 C0 C := by
  obtain ⟨C, hC⟩ := weylLaw_eventually eps C0 C3 h1 h2 hC3
  refine ⟨max (C + 1) 16, fun D sc he p2 p3 p4a _ p4B => ?_⟩
  by_cases hB : ∃ (Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ), DataB D sc C0 Δ w
  · obtain ⟨Δ, w, hB⟩ := hB
    have hv : 0 < D.host.v := lt_of_lt_of_le Real.pi_pos hB.1
    exact weylLawBounds_all D sc C0 C (hC D sc he p2.2.2.1 p2.2.1 p3 p4a p4B)
      (mass_pos_alt D p2.2.2.1 hv _ (by have := D.R.k_ge; omega))
  · exact ⟨fun Δ w h => absurd ⟨Δ, w, h⟩ hB, fun Δ w h => absurd ⟨Δ, w, h⟩ hB,
      fun Δ w h => absurd ⟨Δ, w, h⟩ hB⟩
end Formalism.MainNotions.StandardLattice
