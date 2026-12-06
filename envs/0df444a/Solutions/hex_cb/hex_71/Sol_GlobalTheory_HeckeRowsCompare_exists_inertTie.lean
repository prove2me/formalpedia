-- Prove2me | solution 1 for GlobalTheory.HeckeRowsCompare.exists_inertTie
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:30:42.771036+00:00
-- url     : https://prove2.me/submissions/5e4189ea-9a6d-4cf3-bb56-63930a08367c

import Mathlib
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertLocalIndices
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
import Theorems.hex_7b.hex_95.Thm_GlobalTheory_HeckeRowsCompare_exists_isInertOp
import Theorems.hex_17.hex_99.Thm_GlobalTheory_HeckeRowsCompare_forget_surjective
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution (hC : R.Char F) : ∃ TI, IndefiniteRowSideFullHecke.InertLocalIndices.InertTie R TI := by
  choose s hs using forget_surjective hC
  choose U hU using fun t i => exists_isInertOp hC (s t i)
  refine ⟨U, fun t i => ⟨(s t i).1.2.2, ?_, ?_, hU t i⟩⟩
  · have := (s t i).2.2.2.2.2.2
    rwa [show (s t i).1.2.1 = i.x from congrArg IndefiniteRowSideFullHecke.InertLocalIndices.InertIx.x (hs t i)] at this
  · have := (s t i).2.2.2.2.2.1
    rwa [show IndefiniteRowSideFullHecke.HeckeIntertwinersInert.plF (s t i).1.1 = i.v from congrArg IndefiniteRowSideFullHecke.InertLocalIndices.InertIx.v (hs t i)] at this
