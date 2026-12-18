-- Prove2me | solution 1 for GlobalTheory.T.kernelDatumConditions_at_standardKernelComparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T01:03:56.392181+00:00
-- url     : https://prove2.me/submissions/32ffe8e8-fe62-44c5-8d8e-41c7b1b869a9

import Mathlib
import Definitions.hex_b8.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumConditionsAtStandardKernelComparison
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_52.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumConditionsAtStandardKernelComparisonStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_12.hex_87.Thm_Formalism_L2_Th1_F_Hk1_row
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_da.hex_b2.Thm_GlobalTheory_PdvTie_at_of_stdTie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Formalism.L2.KerInert.AlgTAll → Formalism.L2.KerInert.GenusOneModelExistsLattice → Formalism.L2.KerInert.Rep.CurveDict → Formalism.L2.KerInert.IntInert → ∀ (D : D7) (O : Obj D) (t : KerEntTied O.ex), StdTie D O t → 3 ≤ D.host.splitBound → 5 ≤ O.K.dl1 → 4 ≤ O.K.dl2 → (∀ Ee : OrbitPlaces.Ent D, OrbitPlaces.Shape D O.L O.Gx Ee ∧ ∀ u, ∀ j < D.R.m, ∀ s ∈ D.host.TT, Ee.row u j (false, s) 0 - Ee.row u j (false, s) 1 ≤ 2 * O.L.sc.a) → GlobalTheory.Pdv.At O.ex t.ent := by
  first | exact @GlobalTheory.PdvTie.at_of_stdTie | exact GlobalTheory.PdvTie.at_of_stdTie | (intros; apply GlobalTheory.PdvTie.at_of_stdTie <;> assumption)
end _root_.GlobalTheory.T
