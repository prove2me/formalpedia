-- Prove2me | solution 1 for GlobalTheory.ParahLift.pl_levFn_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T09:45:06.709778+00:00
-- url     : https://prove2.me/submissions/5652fb11-b5d5-4a70-bc1b-44d66c3d70c9

import Mathlib
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_35.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsXdAllIff
import Definitions.hex_4c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JumpsCardOfBuilt
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e7.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CenterEqSum
import Definitions.hex_bd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompOfOne
import Definitions.hex_61.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockDiagonalWithIdentity
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeCongruenceInLevelCharacterOne
import Definitions.hex_91.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjParahoricBlockLift
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_5b.hex_8e.Thm_GlobalTheory_SimilBaseChange_prod_eq_one
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG
open Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
noncomputable section
open GlobalTheory GlobalTheory.ParahLift
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
namespace GlobalTheory.ParahLift
theorem _root_.solution (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (Ld : Formalism.L2.DIV.LevDat E LL n)
    (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (hP : Ld.P.chi = 1)
    (hg : ∀ PP ∈ Ld.Pg, ∀ c ∈ Finset.range Ld.s,
      Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blkOf Ld.r Ld.t) (c + 1) (Formalism.L2.DIV.redFn β PP x) = 1)
    (hq : ∀ PP ∈ Ld.Q, Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blk2 Ld.r) 1 (Formalism.L2.DIV.redFn β PP x) = 1) :
    Formalism.L2.DIV.levFn β Ld x = 1 := by
  unfold Formalism.L2.DIV.levFn
  rw [Finset.prod_eq_one (fun PP hPP => Finset.prod_eq_one (fun c hc => by rw [hg PP hPP c hc, map_one])),
    Finset.prod_eq_one (fun PP hPP => by rw [hq PP hPP, map_one])]
  have h1 : Formalism.L2.DIV.ext1 Ld.P.H Ld.P.chi (Formalism.L2.DIV.rTup β Ld x) = 1 := by
    unfold Formalism.L2.DIV.ext1
    split_ifs
    · rw [hP]; rfl
    · rfl
  rw [h1, mul_one, mul_one]
end GlobalTheory.ParahLift
