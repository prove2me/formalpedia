-- Prove2me | Theorems.hex_16.hex_f4.Thm_P2M_Formalism_IndefR_Fin_PDB_nsmul_neg__ef4721bc0016
-- name    : P2M_Formalism_IndefR_Fin_PDB_nsmul_neg__ef4721bc0016
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:56:02.439732+00:00
-- url     : https://prove2.me/theorems/16f497b3-0c32-5d30-a52e-611228b2ca32
-- title:
--   P2 M Formalism Indef R Fin PDB nsmul neg  ef4721bc0016: P2 M Formalism Indef R Fin PDB nsmul neg  ef4721bc0016
-- statement:
--   The P2 M Formalism Indef R Fin PDB nsmul neg  ef4721bc0016 construction uses the P2 M Formalism Indef R Fin PDB nsmul neg  ef4721bc0016 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDualBIv.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDualBIv.lean#L21-L22

import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_f3.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PsiTrCoreApprox
import Definitions.hex_f4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBIv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_IndefR_Fin_PDB_nsmul_neg__ef4721bc0016 {M : Type*} [AddCommGroup M] (n : ℕ) (a : M) : n • (-a) = -(n • a) := by sorry

alias «Formalism».«IndefR».«Fin».«PDB».«nsmul_neg'» := P2M_Formalism_IndefR_Fin_PDB_nsmul_neg__ef4721bc0016
