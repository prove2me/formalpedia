-- Prove2me | solution 1 for GlobalTheory.InertSame.heckeI_comm_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:14:36.045184+00:00
-- url     : https://prove2.me/submissions/dd3dc16d-73b6-4d1e-9071-09e2ee7464cb

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_b7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalUnitaryExchangeUnimodularLatticesInerStatement
import Definitions.hex_2b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertPathCardCommLatticePathsStatement
import Definitions.hex_d6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowsLiftsHeckeOperatorsCommute
import Theorems.hex_9e.hex_a4.Thm_GlobalTheory_InertSame_paths_equiv
import Theorems.hex_06.hex_67.Thm_Formalism_L2_Col_hi_commute
import Theorems.hex_88.hex_e6.Thm_GlobalTheory_T_inertPath_card_comm_latticePaths
import Theorems.hex_02.hex_fa.Thm_P2M_Formalism_L2_Col_heckeI_op_apply__0f484be9212a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
open Formalism.L2.Col Formalism.HermitianLatticesTheory
open GlobalTheory GlobalTheory.InertSame
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
namespace GlobalTheory.InertSame
theorem _root_.solution (c : DecoPts S E n ST SG) (P : HeightOneSpectrum (𝓞 E)) (hP : conjPrime₂ P = P)
    (hin : ∃ x : 𝓞 E, cO E x - x ∉ P.asIdeal) (hST : ∀ R : ST, R.1 ≠ P) (hSG : ∀ w : SG, w.1 ≠ P)
    (s t : List ℕ) : Commute (heckeI c P.asIdeal s).op (heckeI c P.asIdeal t).op := by
  classical
  refine hi_commute c _ _ _ _ (heckeI_op_apply' c _ s) (heckeI_op_apply' c _ t) fun d f => ?_
  exact GlobalTheory.T.inertPath_card_comm_latticePaths P hST hSG s t d f (paths_equiv P hP hin d.1.N f.1.N d.2.lat f.2.lat d.2.uni f.2.uni s t)
end GlobalTheory.InertSame
