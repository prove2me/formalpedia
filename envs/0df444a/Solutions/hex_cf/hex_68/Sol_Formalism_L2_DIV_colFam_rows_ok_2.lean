-- Prove2me | solution 2 for Formalism.L2.DIV.colFam_rows_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:42:52.287659+00:00
-- url     : https://prove2.me/submissions/ef8b3949-1fb8-4dfe-a366-cef5e047a9b9

import Mathlib
import Definitions.hex_f1.hex_f0.Def_Formalism_LocalToGlobal_Divisibility_LiftLatInst
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_d4.hex_5d.Def_Formalism_LocalToGlobal_Columns_AnisotropicOfPositiveDefinite
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_9a.hex_5b.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundColumns
import Theorems.hex_2f.hex_c3.Thm_Formalism_L2_DIV_heckeCSD_comm
import Theorems.hex_c1.hex_26.Thm_Formalism_L2_DIV_heckeCSD_split
import Theorems.hex_ae.hex_7d.Thm_Formalism_L2_DIV_heckeCSD_comm_trRep
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_fe.hex_01.Thm_Formalism_L2_Col_CSDRat_H_mem
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_11.hex_f1.Thm_Formalism_L2_Col_GSD_Rat_posH
import Theorems.hex_82.hex_ad.Thm_Formalism_L2_Col_MtildeKCSD_good
import Theorems.hex_51.hex_79.Thm_Formalism_L2_Col_MtildeKCSD_rat
import Theorems.hex_cd.hex_57.Thm_Formalism_L2_Col_SplitOff_q_ne_zero
import Theorems.hex_18.hex_73.Thm_Formalism_L2_Col_blockOk_firstValB
import Theorems.hex_a6.hex_dc.Thm_Formalism_L2_Col_csd_hasRatBasis
import Theorems.hex_a9.hex_9e.Thm_Formalism_L2_Col_mtildeK_rat
import Theorems.hex_74.hex_8f.Thm_Formalism_L2_Col_unipotentActionForms_good
import Theorems.hex_2e.hex_5f.Thm_Formalism_L2_Col_unipotentActionForms_rational
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_db.hex_76.Thm_Formalism_L2_DIV_actRat
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_72.hex_6b.Thm_Formalism_Q3_CMConjugation_q_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
variable (hX : X.Ok) (v0 : InfinitePlace X.K) (TU : Finset (Tup X.F X.E X.K S))
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
namespace Formalism.L2.DIV
theorem _root_.solution (commR : ∀ τ : TupF TU, Col.HeckeComm (rowPts W Ch sel τ.1) S0)
    (splitR : ∀ τ : TupF TU, Col.HeckeFieldsIn (rowPts W Ch sel τ.1) S0) (τ : TupF TU) :
    ((colFam W Ch sel hX v0 TU Xg S0 xiVal).R τ).Ok 1 where
  good := Col.MtildeKCSD_good W Ch sel τ.1 hX _
  hrat := Col.CSDRat.H_mem _ (Col.MtildeKCSD_rat W Ch sel τ.1 hX _)
    (Col.csd_hasRatBasis _ (Col.MtildeKCSD_rat W Ch sel τ.1 hX _))
  hpos := fun v => (Col.mtildeK_rat W Ch sel τ.1 hX).posH _ v
  act := Col.unipotentActionForms_good W Ch sel τ.1 hX _
  actRat := Col.unipotentActionForms_rational W Ch sel τ.1 hX _
  comm := heckeCSD_comm _ _ _ _ _ (commR τ)
  split := heckeCSD_split _ _ _ _ _ (splitR τ)
  opG := fun i g => heckeCSD_comm_trRep _ _ _ _ _ _ _ i g
  blocks := Col.blockOk_firstValB (fun j (P : ↥(offSub ∅ Pr.vGs (Col.rowSG Pr sel τ.1) S0)) =>
      Ch.muVal j P.1.1 * xiVal τ.1 P.1.1) (q := fun P => Col.SplitOff.q P.1) R.r R.t_odd.pos
    (by have := R.two_le_m; omega) (fun P => Col.SplitOff.q_ne_zero P.1)
  q_pos := fun P => Nat.pos_of_ne_zero (Col.SplitOff.q_ne_zero P.1)
  pl_inj := Subtype.val_injective
end Formalism.L2.DIV
