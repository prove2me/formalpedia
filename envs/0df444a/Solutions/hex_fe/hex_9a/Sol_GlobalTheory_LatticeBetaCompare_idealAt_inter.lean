-- Prove2me | solution 1 for GlobalTheory.LatticeBetaCompare.idealAt_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:55:36.829988+00:00
-- url     : https://prove2.me/submissions/07053391-d745-4b26-9eda-c0a79044ab24

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ReflexNormIndexIdeal
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Theorems.hex_f9.hex_92.Thm_GlobalTheory_LatticeBetaCompare_detSpan_inter
import Theorems.hex_4c.hex_f9.Thm_GlobalTheory_LatticeBetaCompare_smul_eq_coeI_mul
import Theorems.hex_a9.hex_df.Thm_GlobalTheory_LatticeBetaCompare_extend_coeI
import Theorems.hex_c8.hex_b3.Thm_GlobalTheory_LatticeBetaCompare_idealAt_eq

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
open GlobalTheory GlobalTheory.LatticeBetaCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.GenusLatCompare
open scoped nonZeroDivisors Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H : Host E} (Dw : Datum H) {l : Level H} (c : Coeff l)
namespace GlobalTheory.LatticeBetaCompare
theorem _root_.solution (Λ : Lat E n) (τ : E →+* ℂ) :
    idealAt c Λ.inter τ = coeI c.F ((latIdeal Λ).map (RingOfIntegers.mapRingHom (embF c τ))) * idealAt c Λ.L τ := by
  rw [idealAt_eq, idealAt_eq, detSpan_inter, smul_eq_coeI_mul, map_mul, extend_coeI]
end GlobalTheory.LatticeBetaCompare
