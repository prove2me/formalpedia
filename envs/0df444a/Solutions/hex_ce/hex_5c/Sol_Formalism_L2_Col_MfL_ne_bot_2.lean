-- Prove2me | solution 2 for Formalism.L2.Col.MfL_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:16:30.669983+00:00
-- url     : https://prove2.me/submissions/eef45837-69d1-4c65-b4c7-f598cd04e6e0

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_eb.hex_40.Thm_Formalism_L2_Col_finrank_MramV_pos_ok
import Theorems.hex_7c.hex_03.Thm_Formalism_L2_Col_finrank_MramV_lt
import Theorems.hex_fa.hex_77.Thm_Formalism_L2_Col_nd_lattice_ne_bot
import Theorems.hex_24.hex_e2.Thm_Formalism_L2_Col_MfL_isLattice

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
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) : MfL W Ch u ≠ ⊥ := by
  haveI : Nontrivial (MfV W Ch u) := Module.nontrivial_of_finrank_pos
    (lt_of_lt_of_le (finrank_MramV_pos_ok W Ch hX hPr hbig u) (le_of_lt (finrank_MramV_lt W Ch hX hPr hbig u)))
  exact nd_lattice_ne_bot (MfL_isLattice W Ch hX u)
end Formalism.L2.Col
