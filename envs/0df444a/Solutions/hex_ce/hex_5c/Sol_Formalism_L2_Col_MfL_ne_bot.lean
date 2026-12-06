-- Prove2me | solution 1 for Formalism.L2.Col.MfL_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:25:32.817686+00:00
-- url     : https://prove2.me/submissions/cce56ad1-5df8-4147-94c5-83572f4a64d6

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_24.hex_e2.Thm_Formalism_L2_Col_MfL_isLattice
import Theorems.hex_7c.hex_03.Thm_Formalism_L2_Col_finrank_MramV_lt
import Theorems.hex_eb.hex_40.Thm_Formalism_L2_Col_finrank_MramV_pos_ok
import Theorems.hex_fa.hex_77.Thm_Formalism_L2_Col_nd_lattice_ne_bot
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
variable {X : Fields}
variable {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
theorem solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) : MfL W Ch u ≠ ⊥ := by
  haveI : Nontrivial (MfV W Ch u) := Module.nontrivial_of_finrank_pos
    (lt_of_lt_of_le (finrank_MramV_pos_ok W Ch hX hPr hbig u) (le_of_lt (finrank_MramV_lt W Ch hX hPr hbig u)))
  exact nd_lattice_ne_bot (MfL_isLattice W Ch hX u)
