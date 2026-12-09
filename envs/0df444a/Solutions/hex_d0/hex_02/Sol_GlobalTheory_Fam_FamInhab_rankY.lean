-- Prove2me | solution 1 for GlobalTheory.Fam.FamInhab.rankY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:39:41.191736+00:00
-- url     : https://prove2.me/submissions/a1c6d8f8-244f-4f23-8dcd-08f517851144

import Mathlib
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevChiLift
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitProductRescaleDisjointFinsets
import Definitions.hex_76.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureSecond
import Definitions.hex_cc.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDatOfTower
import Definitions.hex_8b.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsReadsG
import Definitions.hex_e2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotLevGEmpty
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_73.hex_57.Thm_Formalism_IndefR_Seed_FrmC_rank_Yc
import Theorems.hex_1d.hex_04.Thm_GlobalTheory_Chain_StepVac_rank_Yc
import Theorems.hex_ef.hex_e7.Thm_GlobalTheory_HeckeCharacterRestriction_rank_Yc
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.FamInhab
open GlobalTheory.Fam.Inhab
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks]
  [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (P : LevelP R.Pg D.R.r ℂ)
namespace GlobalTheory.Fam.FamInhab
theorem _root_.solution {j : ℕ} (hj : j ≤ D.R.m) : (Yc D j).rank = D.R.r + j * D.R.t := GlobalTheory.Chain.StepVac.rank_Yc hj
end GlobalTheory.Fam.FamInhab
