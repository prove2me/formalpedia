-- Prove2me | solution 1 for Formalism.L2.DIV.valuation_of_entry_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:39:11.626841+00:00
-- url     : https://prove2.me/submissions/0d59d043-87e8-4a8b-88c5-51430f7e37c7

import Definitions.hex_b3.hex_2f.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_PlaceInputAllEntries
import Definitions.hex_8f.hex_d2.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormInvNatCastLeOfDvd
import Definitions.hex_25.hex_67.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_ValuationOfEntryBounds
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_c8.hex_d6.Thm_Formalism_L2_DIV_embeddingIntegral_holds
import Theorems.hex_82.hex_8a.Thm_Formalism_L2_DIV_embedding_lower_bound
import Theorems.hex_af.hex_cb.Thm_Formalism_L2_DIV_path_height_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.DworkPowerSeriesWeights Formalism.DworkPowerSeriesWeights.OddLevelGainBounds Formalism.IncomingBounds
namespace Formalism.L2.DIV
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df1 : DefSide Bs}
    (Dc : DefCols Df1) (u : Dc.Mem) (t : Bs.Tup) (Nu : Submodule (𝓞 K) (Fin (Dc.a u) → K))
    (w : HeightOneSpectrum (𝓞 K)) (sgw : ℝ) (l : ℕ) [Fact l.Prime] (ι : K →+* ℂ_[l])
    (X : PathData K l Bs.J (Fin (Dc.a u) → K) (Fin (Df1.nV t) → K)) (D : ℕ) (j1 : Bs.J) (s : Bs.J → ℝ)
    (hι : EmbAt w l ι)
    (hX : IsExpansion X ι (Dc.Pt u t) (Nu : Set (Fin (Dc.a u) → K)) (Df1.Mt t : Set (Fin (Df1.nV t) → K)))
    (hc : ColsInt X w (Nu : Set (Fin (Dc.a u) → K))) (hr : RowsInt X w (Df1.Mt t : Set (Fin (Df1.nV t) → K)))
    (hl : LastInt X) (hu : UnitsInt X) (hD : StabDvd X D j1)
    (he : ∀ π j, ‖X.e π j‖ ≤ ‖(l : ℂ_[l])‖ ^ (s j))
    (hs : sgw ≤ (ramw w : ℝ) * ∑ j, (s j - (padicValNat l D : ℝ))) :
    LocalValuationBoundAt Dc u t Nu w sgw := by
  intro φ hφ F hF
  by_cases h0 : Dc.Pt u t φ F = 0
  · exact Or.inl h0
  · right
    have hb := path_height_bound K l Bs.J _ _ X ι D j1 s φ F
      (fun π => embeddingIntegral_holds K w l ι hι _ (hc π φ hφ)) (fun π => embeddingIntegral_holds K w l ι hι _ (hr π F hF)) hl hu hD he
    rw [← hX φ hφ F hF] at hb
    exact hs.trans (embedding_lower_bound K w l ι hι _ _ h0 hb)
end Formalism.L2.DIV
