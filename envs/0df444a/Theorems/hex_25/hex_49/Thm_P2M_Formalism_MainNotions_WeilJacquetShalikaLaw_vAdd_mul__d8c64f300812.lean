-- Prove2me | Theorems.hex_25.hex_49.Thm_P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_vAdd_mul__d8c64f300812
-- name    : P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_vAdd_mul__d8c64f300812
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:51:58.764223+00:00
-- url     : https://prove2.me/theorems/25499308-81b4-4811-9af1-6988bc133841
-- title:
--   P2 M Formalism Main Notions Weil Jacquet Shalika Law v Add mul  d8c64f300812: P2 M Formalism Main Notions Weil Jacquet Shalika Law v Add mul  d8c64f300812
-- statement:
--   The P2 M Formalism Main Notions Weil Jacquet Shalika Law v Add mul  d8c64f300812 construction uses the P2 M Formalism Main Notions Weil Jacquet Shalika Law v Add mul  d8c64f300812 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean#L395-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean#L395-L399

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_28.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_DvdCondNIffCls
import Definitions.hex_63.hex_56.Def_Development_AutomorphicArithmetic_OrbitLabellings_NotIsCsOfGIdx
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}

theorem P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_vAdd_mul__d8c64f300812 {Kk : Type} [Field Kk] [NumberField Kk] (w : HeightOneSpectrum (𝓞 Kk)) {x y : Kk} (hx : x ≠ 0)
    (hy : y ≠ 0) : vAdd w (x * y) = vAdd w x + vAdd w y := by sorry

alias «Formalism».«MainNotions».«WeilJacquetShalikaLaw».«vAdd_mul'» := P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_vAdd_mul__d8c64f300812
