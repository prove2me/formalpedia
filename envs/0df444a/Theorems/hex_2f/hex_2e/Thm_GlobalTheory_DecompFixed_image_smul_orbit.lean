-- Prove2me | Theorems.hex_2f.hex_2e.Thm_GlobalTheory_DecompFixed_image_smul_orbit
-- name    : GlobalTheory.DecompFixed.image_smul_orbit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:01:17.782125+00:00
-- url     : https://prove2.me/theorems/2f2e21a4-59d0-5934-9234-5aec867c43a4
-- title:
--   Decomp Fixed: image smul orbit
-- statement:
--   The Decomp Fixed construction uses the image smul orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxIntegralClosure.lean#L166-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxIntegralClosure.lean#L166-L173

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_02.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxIntegralClosure
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DecompFixed
open Pointwise IsLocalRing Polynomial
variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] [Finite G]
  [MulSemiringAction G B] [SMulCommClass G A B]

theorem GlobalTheory.DecompFixed.image_smul_orbit {α : Type} [MulAction G α] [Fintype G] [DecidableEq α] (w : α) (g : G) :
    (Finset.univ.image (fun h : G => h • w)).image (fun z => g • z) =
      Finset.univ.image (fun h : G => h • w) := by sorry
