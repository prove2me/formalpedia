-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Slice.mu_kron
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:57:25.189703+00:00
-- url     : https://prove2.me/submissions/a5e4e329-49e6-4a1d-935f-febcdc45c81b

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Theorems.hex_46.hex_94.Thm_Formalism_L2_Col_T2_kron_mu
import Theorems.hex_dd.hex_b9.Thm_Formalism_L2_Col_GSD_Slice_kron_maj
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_5f.hex_c6.Thm_Formalism_L2_Col_GSD_PosH_frameOK
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_11.hex_f1.Thm_Formalism_L2_Col_GSD_Rat_posH
import Theorems.hex_80.hex_e5.Thm_Formalism_L2_Col_GSD_intDel_isLattice
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder IsDedekindDomain
open scoped Matrix Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.DIV Formalism.LFunctionChainParameters.LLcv
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
  {A : Type} [Group A] [MulAction A S.D] [SMulCommClass A S.G S.D]
namespace Formalism.L2.Col.GSD
namespace Slice
theorem _root_.solution [IsTotallyComplex K] [Fintype A] (σ : S.Slice A) (R : S.Rat) (h : S.Ok)
    (hD : ∀ d, Submodule.IsLattice K (S.Del d)) (hW0 : (S.restr σ.T).intDel ≠ ⊥)
    {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] (t : Matrix β A ℤ)
    (hinj : Function.Injective (T2.kronMap K (S.restr σ.T).EqFun t)) (hdet : 0 < (t * tᵀ).det) :
    (S.toH h ((T2.piL β (S.restr σ.T).intDel).map ((σ.kron t).restrictScalars (𝓞 K)))).mu =
      (σ.WH h).mu - Real.log (((t * tᵀ).det : ℤ) : ℝ) / (Fintype.card β : ℝ) :=
  T2.kron_mu (S.toH h ⊥) (σ.WH h) ((R.posH h).frameOK ⊥)
    (((R.restr σ.T).posH (S.restr_ok h σ.T)).good
      ((S.restr σ.T).intDel_isLattice (S.restr_ok h σ.T) fun d => hD _)) hW0 (σ.kron t)
    (σ.split.symm.injective.comp hinj) (t * tᵀ) hdet (σ.kron_maj R h t)
end Slice
end Formalism.L2.Col.GSD
