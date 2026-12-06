-- Prove2me | solution 1 for GlobalTheory.RowTieRead.inner_io_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:45:00.198246+00:00
-- url     : https://prove2.me/submissions/5a74ff2a-a43e-496b-b3cc-b6adc5ec28be

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_6f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakCompatibilityOfRealRowSideAdelicChain
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_RowTieRead_ioC_coe
import Theorems.hex_b7.hex_c7.Thm_GlobalTheory_RowTieRead_ioOK
import Theorems.hex_8a.hex_6a.Thm_GlobalTheory_RowTieRead_nuW_pos
import Theorems.hex_cc.hex_09.Thm_GlobalTheory_RowTieRead_fdW_pos
import Theorems.hex_5d.hex_26.Thm_GlobalTheory_RowTieRead_cW_pos
import Theorems.hex_64.hex_35.Thm_GlobalTheory_RowTieRead_eW_succ_eq
import Theorems.hex_27.hex_e7.Thm_GlobalTheory_RowTieRead_ipT_eq
import Theorems.hex_d6.hex_a3.Thm_GlobalTheory_RowTieRead_weightedInner_eq
import Theorems.hex_39.hex_11.Thm_GlobalTheory_RowTieRead_eW_incl
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.RecTie
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.RowTieRead
open GlobalTheory.HilbertLevels
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R)
variable (I : RowIds (RowSide.sharp D) (toChainReal R F tupT hm hTop) true)
variable {n : ℕ} {bs : OrthonormalBasis (Fin n) ℂ D.what₂.EE} {ty : Fin n → D.what₂.FT}
namespace GlobalTheory.RowTieRead
theorem _root_.solution (hC : R.IsChain)
    (hRS : RowSideReal (RowSide.sharp D) (toChainReal R F tupT hm hTop) true I bs ty)
    (μ : D.what₂.Tup) (hμ : Used0 D μ) (j : ℕ) (hj : j + 1 + 1 < D.R.m) (x : D.what₂.Mult μ (j + 1))
    (y : D.what₂.Mult μ (j + 1 + 1)) :
    ⟪x, D.what₂.io μ (j + 1) y⟫_ℂ = (cW F (j + 1) : ℂ) * ipT (R.MY (j + 1)) (nuW R F (tupT μ) (j + 1)) (fdW R (tupT μ) (j + 1))
      (R.ioY (tupT μ) (j + 1) (eW R F tupT hm hTop I μ hμ (j + 1 + 1) y)).1 (eW R F tupT hm hTop I μ hμ (j + 1) x).1 := by
  rw [nuW_pos R F (tupT μ) (j + 1) (by omega), fdW_pos R (tupT μ) (j + 1) (by omega), cW_pos F (j + 1) (by omega),
    ipT_eq, eW_incl R F tupT hm hTop I μ hμ (j + 1 + 1) (by omega) (by omega) y,
    eW_succ_eq R F tupT hm hTop I μ hμ (j + 1) (by omega) (by omega) x]
  exact (hRS.io μ hμ (ioOK R F tupT hm hTop hC true μ) (j + 1) (by omega) (by omega) x y).trans
    ((congrArg ((toChainReal R F tupT hm hTop).ipP true μ (j + 1) (I.jM μ hμ (j + 1) (by omega) (by omega) x).1)
      (ioC_coe R F tupT hm hTop true μ (j + 1) hj _)).trans (weightedInner_eq R F tupT hm hTop μ (j + 1) _ _))
end GlobalTheory.RowTieRead
