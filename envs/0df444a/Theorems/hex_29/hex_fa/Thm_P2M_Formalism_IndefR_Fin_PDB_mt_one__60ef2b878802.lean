-- Prove2me | Theorems.hex_29.hex_fa.Thm_P2M_Formalism_IndefR_Fin_PDB_mt_one__60ef2b878802
-- name    : P2M_Formalism_IndefR_Fin_PDB_mt_one__60ef2b878802
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:27:14.944577+00:00
-- url     : https://prove2.me/theorems/29fa31bd-97d8-5779-8b61-522299f9353f
-- title:
--   P2 M Formalism Indef R Fin PDB mt one  60ef2b878802: P2 M Formalism Indef R Fin PDB mt one  60ef2b878802
-- statement:
--   The P2 M Formalism Indef R Fin PDB mt one  60ef2b878802 construction uses the P2 M Formalism Indef R Fin PDB mt one  60ef2b878802 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsNatIntFMat.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsNatIntFMat.lean#L22-L23

import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_5c.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsNatIntFMat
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

theorem P2M_Formalism_IndefR_Fin_PDB_mt_one__60ef2b878802 (V : HSp D) : mt V 1 = 1 := by sorry

alias «Formalism».«IndefR».«Fin».«PDB».«mt_one'» := P2M_Formalism_IndefR_Fin_PDB_mt_one__60ef2b878802
