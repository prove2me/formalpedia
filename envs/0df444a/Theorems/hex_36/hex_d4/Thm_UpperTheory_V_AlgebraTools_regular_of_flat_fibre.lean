-- Prove2me | Theorems.hex_36.hex_d4.Thm_UpperTheory_V_AlgebraTools_regular_of_flat_fibre
-- name    : UpperTheory.V.AlgebraTools.regular_of_flat_fibre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:15:07.227731+00:00
-- url     : https://prove2.me/theorems/36d47ece-0143-5a49-9cd1-61319db42525
-- title:
--   Algebra Tools: regular of flat fibre
-- statement:
--   The Algebra Tools construction uses the regular of flat fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaFlatReg.lean#L48-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaFlatReg.lean#L48-L69

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_8e.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotExtend
import Definitions.hex_75.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotOfSpan
import Definitions.hex_f7.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaFlatReg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.regular_of_flat_fibre :
    ∀ (A B : Type) [CommRing A] [IsRegularLocalRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
      [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
      [IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))],
      IsRegularLocalRing B ∧ ∀ (κ : Type) [Fintype κ] (x : κ → A), CotInd A x → CotInd B (fun k => algebraMap A B (x k)) := by sorry
