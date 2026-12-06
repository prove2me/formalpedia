-- Prove2me | Theorems.hex_2a.hex_57.Thm_GlobalTheory_KerStd_AdBas_dualM_left
-- name    : GlobalTheory.KerStd.AdBas.dualM_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:20:49.423182+00:00
-- url     : https://prove2.me/theorems/2a57cbaf-e67b-5e77-a575-bf300cb0b2f9
-- title:
--   Ad Bas: dual M left
-- statement:
--   The Ad Bas construction uses the dual M left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsStandardBasesLatticeAtPlaceOfAdaptedBases.lean#L22-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsStandardBasesLatticeAtPlaceOfAdaptedBases.lean#L22-L41

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTauEmbPosPlConjEq
import Definitions.hex_0f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartnerPlaceInvolutiveNormConjEqStatement
import Definitions.hex_4c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
noncomputable section
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.AdBas
variable {D : D7}

theorem GlobalTheory.KerStd.AdBas.dualM_left {N : ℕ} (M : Matrix (Fin N) (Fin N) D.host.E) (hM : M.det ≠ 0) :
    ((Formalism.L2.Ker.dualM M).map D.host.conj).transpose * M = 1 := by sorry
