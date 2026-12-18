-- Prove2me | Theorems.hex_19.hex_81.Thm_GlobalTheory_AV_AbVar_DegNorm_isIsogeny_and_deg_ne_zero
-- name    : GlobalTheory.AV.AbVar.DegNorm.isIsogeny_and_deg_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:12:46.269366+00:00
-- url     : https://prove2.me/theorems/1981e71e-cefd-59b6-8355-a31ff1fa5d60
-- title:
--   Deg Norm: is Isogeny and deg ne zero
-- statement:
--   The Deg Norm construction uses the is Isogeny and deg ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsogenyAndPrimeDvdDegOfDvdNorm.lean#L34-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsogenyAndPrimeDvdDegOfDvdNorm.lean#L34-L53

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_49.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegAevalEqProdAroots
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyCompIffAndDegreeMul
import Definitions.hex_db.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIntCastSmulIsogenyDegree
import Definitions.hex_82.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyEndCharpolySpec
import Definitions.hex_dd.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqMinpolyPow
import Definitions.hex_2d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyAndPrimeDvdDegOfDvdNorm
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.AV GlobalTheory.AV.AbVar NumberField Polynomial
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.AV.AbVar.DegNorm

theorem GlobalTheory.AV.AbVar.DegNorm.isIsogeny_and_deg_ne_zero {K : Type} [Field K] (A : AbVar K) {F : Type} [Field F] [NumberField F]
    (ι : 𝓞 F →+* End A) (z : 𝓞 F) (hz : z ≠ 0) :
    IsIsogeny (A := A) (B := A) (ι z) ∧ deg (A := A) (B := A) (ι z) ≠ 0 := by sorry
