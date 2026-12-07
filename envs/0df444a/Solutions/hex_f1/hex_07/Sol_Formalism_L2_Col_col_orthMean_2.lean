-- Prove2me | solution 2 for Formalism.L2.Col.col_orthMean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:46:38.550135+00:00
-- url     : https://prove2.me/submissions/c576b665-3fec-41a8-9d46-1b3f90ba038d

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Theorems.hex_ab.hex_ab.Thm_Formalism_L2_Col_GSD_orth_of_free
import Theorems.hex_5b.hex_e7.Thm_Formalism_L2_Col_CoefPk_V_nontrivial
import Theorems.hex_9e.hex_3e.Thm_Formalism_L2_Col_colCl_nonempty
import Theorems.hex_4c.hex_36.Thm_Formalism_L2_Col_colRat
import Theorems.hex_c2.hex_01.Thm_Formalism_L2_Col_thl_colDel_isLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality Formalism.HermitianLatticesTheory
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) :
    (colGSD W Ch u 0).OrthMean (colOk W Ch hX u 0) :=
  haveI := colCl_nonempty W Ch u
  haveI : Nontrivial (colGSD W Ch u 0).V := (colVal W u 0 (Pr.vT u) Pr.vGs).V_nontrivial
  (GSD.orth_of_free (colOk W Ch hX u 0) (colFree W Ch hX hPr hbig u) (colRat W Ch hX u 0) (thl_colDel_isLattice W Ch u 0)).1
end Formalism.L2.Col
