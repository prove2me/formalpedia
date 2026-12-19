-- Prove2me | solution 1 for GlobalTheory.Mem.R3.ResEx.pins_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T07:26:30.332949+00:00
-- url     : https://prove2.me/submissions/50bae03d-3b85-4abd-b8ad-5e9a22fa522a

import Mathlib
import Definitions.hex_f6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ComplexSidePlacesIffMemNonzeroIndexPlaces
import Definitions.hex_f6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeoHalfUpd
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_e2.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IntertwinersExistScalarUpdateInvariant
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_5e.hex_63.Thm_Formalism_LatticeBaseChangeAlt_LatticeIndexBis_core
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_68.hex_7f.Thm_GlobalTheory_Mem_R3_Dat_newTup
import Theorems.hex_8b.hex_07.Thm_GlobalTheory_Mem_R3_Res_pins
import Theorems.hex_41.hex_fc.Thm_GlobalTheory_Mem_R3_columnChoiceReferenceFace_eq_bareFaceTwoLevels
import Theorems.hex_c9.hex_c2.Thm_GlobalTheory_Mem_R3_inclU_injective
import Theorems.hex_31.hex_70.Thm_GlobalTheory_Mem_R3_usedOf_mono
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.ResEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Stages} {px : PreX X.B.toPre} {I : ColIn X.B px} {hX : X.B.fields.Ok} {T : Top.TwDat X.B}
  {Wt Wt' : Set X.B.places.Pl}
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.R3.ResEx
theorem _root_.solution (z : Dat X I hX T Wt) (h : Wt' ⊆ Wt) (hc : ConjStable X Wt') (e : z.R.toRealDat.ExAt) (k l)
    (hs : ((z.resR h).updS k l).IsScal (face0 X I hX (usedOf I T Wt') z.Xg z.tr)) :
    Pins ((z.resR h).updS k l) (face0 X I hX (usedOf I T Wt') z.Xg z.tr) z.cG := by
  have hp := z.pins
  rw [columnChoiceReferenceFace_eq_bareFaceTwoLevels] at hp hs ⊢
  exact pins_updS (A3 := famR X I hX (usedOf I T Wt) z.Xg z.tr) (Ks := z.core.Q.c.F) (f := inclU I (usedOf_mono I T h))
    (μ := mu0F (X := X.B.fields) (tuOf I (usedOf I T Wt'))) (R := z.R) (P0 := lev0 I) (ψ0 := chr0 I) (P1 := lev1 I) (ψ1 := chr1 I)
    (mu := z.resMu h) (tw := z.resTw Wt') (inclU_injective (usedOf_mono I T h)) (cG := z.cG) hp e (z.newTup h hc) k l hs
end GlobalTheory.Mem.R3.ResEx
