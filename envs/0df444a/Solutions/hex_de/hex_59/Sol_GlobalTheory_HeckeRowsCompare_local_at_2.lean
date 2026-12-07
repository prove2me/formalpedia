-- Prove2me | solution 2 for GlobalTheory.HeckeRowsCompare.local_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:45.436193+00:00
-- url     : https://prove2.me/submissions/0e6e5eb1-0133-4834-ad55-010a37585ed9

import Mathlib
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertLocalIndices
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
import Theorems.hex_21.hex_63.Thm_GlobalTheory_HeckeRowsCompare_local_data

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeRowsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.HeckeRowsCompare
theorem _root_.solution (hC : R.Char F) {t : T} (i : IndefiniteRowSideFullHecke.InertLocalIndices.InertIx R t) :
    GlobalTheory.HkB.LocSplit (IndefiniteRowSideFullHecke.InertLocalIndices.levX R t) (locGrp D.sp.X' i.v) ∧
      (∀ k : IndefiniteRowSideFullHecke.InertLocalIndices.levX R t, (k : Bridge.Gf D.sp.X') ∈ locGrp D.sp.X' i.v →
        (levEnv D.sp.X' R.βX (R.datXt t)).χ k = 1) ∧
      ∀ x ∈ locGrp D.sp.X' i.v, ∃ B : Finset (Bridge.Gf D.sp.X'),
        Bridge.IsDC (IndefiniteRowSideFullHecke.InertLocalIndices.levX R t) x B ∧ ∀ b ∈ B, b ∈ locGrp D.sp.X' i.v :=
  hC.lev.βX.elim fun _ hc =>
    local_data D.sp.X' R.βX R.ΛX (R.datXt t) (by rwa [one_pow] at hc) i.inert (fun h => i.offS (hC.fam.Sb h)) i.offQ
end GlobalTheory.HeckeRowsCompare
