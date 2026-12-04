-- Prove2me | solution 1 for GlobalTheory.MatchCoord.valF_sec_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:38:36.189892+00:00
-- url     : https://prove2.me/submissions/95347f0f-be6b-40d5-88ff-9637858c25b0

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_MatchCoord_mem_of_le
import Theorems.hex_50.hex_d2.Thm_GlobalTheory_MatchCoord_valF_ne_zero_iff
import Theorems.hex_2c.hex_ff.Thm_GlobalTheory_AmpleSpan_isUnit_gs_iff
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_AmpleSpan_mem_nonzeroLocus_iff_gs
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable {x : Sp F ⟶ X} {U V : X.Opens}
namespace GlobalTheory.MatchCoord
theorem _root_.solution {H : LB X} (t : H.Sec) {k : H.ι} (h : ⊤ ≤ x ⁻¹ᵁ H.U k) :
    valF x (H.U k) (t.f k) ≠ 0 ↔ ⊤ ≤ x ⁻¹ᵁ nonzeroLocus t := by
  rw [valF_ne_zero_iff h, top_le_iff_mem x _ (pt F), top_le_iff_mem x _ (pt F),
    mem_nonzeroLocus_iff_gs t x _ (mem_of_le h), isUnit_gs_iff x _ _ (mem_of_le h)]
end GlobalTheory.MatchCoord
