-- Prove2me | Theorems.hex_1e.hex_9a.Thm_UpperTheory_V_AlgebraTools_Cx_Hom_coe_Z
-- name    : UpperTheory.V.AlgebraTools.Cx.Hom.coe_Z
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:13.71671+00:00
-- url     : https://prove2.me/theorems/1e9abe11-98cf-5862-800a-dd6f4e67674a
-- title:
--   Hom: coe Z
-- statement:
--   The Hom construction uses the coe Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ContinuousContractNth.lean#L80-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ContinuousContractNth.lean#L80-L80

import Mathlib
import Definitions.hex_b9.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ContinuousContractNth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
attribute [instance] Cx.grp Cx.mod
open UpperTheory.V.AlgebraTools.Cx
variable {A : Type} [CommRing A]
open UpperTheory.V.AlgebraTools.Cx.Hom
variable {K L N : Cx A}

theorem UpperTheory.V.AlgebraTools.Cx.Hom.coe_Z (φ : Hom K L) {n : ℕ} (z : K.Z n) : (φ.Z n z).1 = φ.f n z.1 := by sorry
