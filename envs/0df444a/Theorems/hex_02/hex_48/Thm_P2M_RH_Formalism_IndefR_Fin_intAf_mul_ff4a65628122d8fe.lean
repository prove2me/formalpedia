-- Prove2me | Theorems.hex_02.hex_48.Thm_P2M_RH_Formalism_IndefR_Fin_intAf_mul_ff4a65628122d8fe
-- name    : P2M_RH_Formalism_IndefR_Fin_intAf_mul_ff4a65628122d8fe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:16:21.597233+00:00
-- url     : https://prove2.me/theorems/02480ba6-c6f4-5766-ae61-022308c470de
-- title:
--   P2 M RH Formalism Indef R Fin int Af mul ff4a65628122d8fe: P2 M RH Formalism Indef R Fin int Af mul ff4a65628122d8fe
-- statement:
--   The P2 M RH Formalism Indef R Fin int Af mul ff4a65628122d8fe construction uses the P2 M RH Formalism Indef R Fin int Af mul ff4a65628122d8fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemUniq.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemUniq.lean#L53-L54

import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_RH_Formalism_IndefR_Fin_intAf_mul_ff4a65628122d8fe {a a' : Af D.host.F} (ha : a ∈ intAf D.host.F) (ha' : a' ∈ intAf D.host.F) :
    a * a' ∈ intAf D.host.F := by sorry

alias «Formalism».«IndefR».«Fin».«intAf_mul» := P2M_RH_Formalism_IndefR_Fin_intAf_mul_ff4a65628122d8fe
