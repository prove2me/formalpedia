-- Prove2me | solution 1 for Formalism.L2.Col.Mu0H_good
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:17:27.642233+00:00
-- url     : https://prove2.me/submissions/106ae1b7-cff8-44d4-9571-0a1e2e5ac23d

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
import Theorems.hex_8a.hex_2a.Thm_Formalism_L2_Col_DecoSet_finite_reps
import Theorems.hex_a7.hex_57.Thm_Formalism_L2_Col_DecoSet_finite_stabilizer
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_80.hex_e5.Thm_Formalism_L2_Col_GSD_intDel_isLattice
import Theorems.hex_12.hex_2b.Thm_Formalism_L2_Col_colPosH
import Theorems.hex_54.hex_1b.Thm_Formalism_L2_Col_colVal_del_smul
import Theorems.hex_2b.hex_b1.Thm_Formalism_L2_Col_colVal_nab_smul
import Theorems.hex_05.hex_42.Thm_Formalism_L2_Col_posStar_of_conj
import Theorems.hex_00.hex_df.Thm_Formalism_L2_Col_roundPk_inv
import Theorems.hex_c2.hex_01.Thm_Formalism_L2_Col_thl_colDel_isLattice
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Cols
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
end Cols
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Form
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
end Form
end Formalism.L2.Col
end
end
section
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.Col
open Formalism.DivisionValues Formalism.L2.DIV
attribute [local instance] GSD.grpG GSD.actD GSD.addV GSD.modV GSD.modOV GSD.towV GSD.finιV GSD.decιV
namespace GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
end GSD
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Form
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
end Form
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Roots
variable {K : Type} [Field K] [NumberField K]
end Roots
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Roots
variable {K : Type} [Field K] [NumberField K]
end Roots
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Form
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
end Form
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Cols
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
end Cols
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
section Cols
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (hX : X.Ok)
include hX
theorem thl_ColL_isLattice (u : Pr.Word) (j : ℕ) : Submodule.IsLattice X.K (ColL W Ch u j) :=
  (colGSD W Ch u j).intDel_isLattice (colOk W Ch hX u j) (thl_colDel_isLattice W Ch u j)
end Cols
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
section Cols
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (hX : X.Ok)
theorem latH_good (u : Pr.Word) (j : ℕ) : (latH W Ch hX u j).Good :=
  (colPosH W Ch hX u j).good (thl_ColL_isLattice W Ch hX u j)
end Cols
end Formalism.L2.Col
end
end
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (hX : X.Ok)
theorem solution (u : Pr.Word) : (Mu0H W Ch hX u).Good := by
  exact latH_good W Ch hX u 0
