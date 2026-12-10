-- Prove2me | Theorems.hex_2b.hex_91.Thm_GlobalTheory_FormsSharpTie_natW_add_shift
-- name    : GlobalTheory.FormsSharpTie.natW_add_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:24:17.038172+00:00
-- url     : https://prove2.me/theorems/2b911fd3-f693-5143-9cbe-a5e91a4edc7d
-- title:
--   Forms Sharp Tie: nat W add shift
-- statement:
--   The Forms Sharp Tie construction uses the nat W add shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormsSharpAtOfValTied.lean#L177-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormsSharpAtOfValTied.lean#L177-L183

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
import Definitions.hex_01.hex_c5.Def_Formalism_LocalToGlobal_InertKernelTheory_K2OfAgreements
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_c8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsSharpAtOfValTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormsSharpTie
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.KerInert.K2

theorem GlobalTheory.FormsSharpTie.natW_add_shift {N : ℕ} (l : DomWeight N) (c : ℤ) (r : Fin N) :
    ((l.natW r : ℕ) : ℤ) + (shW l c).detShift = (shW l c).w r := by sorry
