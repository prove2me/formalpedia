-- Prove2me | Theorems.hex_1d.hex_10.Thm_GlobalTheory_TwV_Xc_PrimeAt_iw_algebraMap
-- name    : GlobalTheory.TwV.Xc.PrimeAt.iw_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:49:51.401743+00:00
-- url     : https://prove2.me/theorems/1d10b415-a50f-592a-9509-44fa50e39a36
-- title:
--   Prime At: iw algebra Map
-- statement:
--   The Prime At construction uses the iw algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPrimeUnderFirstFactorAtPlaceOverP.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPrimeUnderFirstFactorAtPlaceOverP.lean#L55-L64

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_85.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPrimeUnderFirstFactorAtPlaceOverP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG Formalism.L2.DIV Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.PrimeAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n p : ℕ} {G : GAtP p}

theorem GlobalTheory.TwV.Xc.PrimeAt.iw_algebraMap (A : LocAt F E n G) (hA : SplAlg A) (v : Fin G.P.nV) (f : F) :
    A.iw v (algebraMap F E f) = (A.eQ v).symm (algebraMap F ((A.pl v).1.adicCompletion F) f) := by sorry
