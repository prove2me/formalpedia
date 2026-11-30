-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_volRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:36:30.518587+00:00
-- url     : https://prove2.me/submissions/e51f9938-d640-4982-98b4-d790a31680cb

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
import Theorems.hex_d9.hex_35.Thm_Formalism_HermitianLatticeCounting_Final_CuspThresholdCounts_volLevel
import Theorems.hex_97.hex_c0.Thm_Formalism_MainNotions_BridgeLemma_one_le_autInst_f
import Theorems.hex_e5.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_one_le_discriminant_root
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) {n₀ : ℕ} {A : ℝ} (hn₀ : 1 ≤ n₀) (hX : X.HypB n₀ A) (C volK : ℝ) (hK : 0 < volK)
    (h1 : X.I.vol X.μf X.fund ≤ cn_Y X ^ (C * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ)))
    (h2 : volK⁻¹ ≤ (X.g : ℝ) ^ (2 * X.I.n ^ 2 * X.I.f)) :
    X.I.vol X.μf X.fund / volK ≤ cn_Y X ^ ((C + 2) * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ)) :=
  Formalism.HermitianLatticeCounting.Final.CuspThresholdCounts.volLevel C X.I.n X.I.f X.I.rd (X.g : ℝ) X.b _ volK (le_trans hn₀ hX.1.1) (one_le_autInst_f X.I)
    (one_le_discriminant_root X.I) (by exact_mod_cast hX.1.2.2.2.2.2.2.2.1) hX.1.2.2.1 hK h1 h2
end Formalism.MainNotions.LeviCoordinates
