-- Prove2me | Theorems.hex_36.hex_f6.Thm_P2M_GlobalTheory_PdvKm_frDet_ne_zero__c6e2ea447449
-- name    : P2M_GlobalTheory_PdvKm_frDet_ne_zero__c6e2ea447449
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:56:19.346483+00:00
-- url     : https://prove2.me/theorems/36f6ecc5-0908-5b9c-b2d4-a5511b04ba23
-- title:
--   P2 M Global Theory Pdv Km fr Det ne zero  c6e2ea447449: P2 M Global Theory Pdv Km fr Det ne zero  c6e2ea447449
-- statement:
--   The P2 M Global Theory Pdv Km fr Det ne zero  c6e2ea447449 construction uses the P2 M Global Theory Pdv Km fr Det ne zero  c6e2ea447449 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L616-L627
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L616-L627

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
open MvPolynomial
variable {K : Type} [Field K]

theorem P2M_GlobalTheory_PdvKm_frDet_ne_zero__c6e2ea447449 {ι : Type} {a : ℕ} (τ : ι) : frDet K a τ ≠ 0 := by sorry

alias «GlobalTheory».«PdvKm».«frDet_ne_zero'» := P2M_GlobalTheory_PdvKm_frDet_ne_zero__c6e2ea447449
