-- Prove2me | solution 1 for Formalism.L2.Col.thl_colDel_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:20:01.506797+00:00
-- url     : https://prove2.me/submissions/102b082e-ff55-4f5b-b923-02d8ab9ac576

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Theorems.hex_bb.hex_80.Thm_Formalism_L2_Col_Deco_Ok_Lsh_lattice
import Theorems.hex_fa.hex_30.Thm_Formalism_L2_DIV_dualFrameLattice_holds
import Theorems.hex_97.hex_59.Thm_Formalism_L2_DIV_nablaDeltaLattice_holds
import Theorems.hex_b6.hex_fa.Thm_Formalism_L2_DIV_tauLatticeLattice_holds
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
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
theorem solution (u : Pr.Word) (j : ℕ) (d : (colGSD W Ch u j).D) :
    Submodule.IsLattice X.K ((colGSD W Ch u j).Del d) := by
  exact (nablaDeltaLattice_holds X.K X.Tau (R.N j) (W.lamTrue u j) _ fun τ =>
    (dualFrameLattice_holds X.K (R.N j) 1 _ (by simp) (tauLatticeLattice_holds X.E X.K X.Tau (R.N j) X.emb τ _
      (d : DecoSet X.E (R.N j) (Pr.vT u) Pr.vGs).2.Lsh_lattice)).1).2
