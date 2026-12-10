-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.geQ_fock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:46:44.26131+00:00
-- url     : https://prove2.me/submissions/655cf900-9356-4556-8972-175e34762c1c

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Theorems.hex_71.hex_61.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_mono
import Theorems.hex_4a.hex_bf.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_mul
import Theorems.hex_38.hex_5e.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_sum
import Theorems.hex_e9.hex_84.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_expFact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution [hp : Fact p.Prime] (S : UniformizedDVR p O) {n' k : ℕ} (d : Fin n' → ℕ)
    (G T : MvPolynomial (TV n' k) (KK O)) {t : ℝ} (hd : HasMultideg G d) (hG : CoefGe p G 0) (hT : CoefGe p T t) :
    geQ (vK p (fock G T)) (t + twiceValuationFactorialProduct p d - (kapFl p k d : ℝ)) := by
  unfold fock
  refine geQ_sum _ _ fun m hm => ?_
  have hm' : ∀ s, multideg m s = d s := by
    have := (MvPolynomial.mem_restrictSupport_iff (KK O)).1 hd
    exact this hm
  have h1 := geQ_mul _ _ (geQ_mul _ _ (hG m) (hT m)) (geQ_expFact S d m hm')
  refine geQ_mono ?_ h1
  linarith
end Formalism.MainNotions.Proposition5Numerics
