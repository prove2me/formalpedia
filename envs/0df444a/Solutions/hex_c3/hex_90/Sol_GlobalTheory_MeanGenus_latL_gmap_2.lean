-- Prove2me | solution 2 for GlobalTheory.MeanGenus.latL_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:25:29.096217+00:00
-- url     : https://prove2.me/submissions/b971d97f-1a40-4615-a418-2374c6e31259

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRepsOfFinite
import Definitions.hex_8a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameMiddleConjugateUnipotentStatement
import Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowBaseLatticesMemSameHermitianGenusStatement
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardMiddleLatticesOverGenusLatticeStatement
import Definitions.hex_f4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesMeanEqGenusMean
import Theorems.hex_f2.hex_a7.Thm_GlobalTheory_MeanGenus_Lsub_congr
import Theorems.hex_27.hex_61.Thm_GlobalTheory_MeanGenus_Lsub_gmap
import Theorems.hex_4d.hex_6e.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_gmap
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_4b.hex_25.Thm_GlobalTheory_LoopC_GluingNum_Lsub_gmap
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MeanGenus
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
namespace GlobalTheory.MeanGenus
theorem _root_.solution {γ g} (hγ : γ ∈ stabF D F0) (h : Induces F0 γ g) (Λ : LatV D) :
    latL D F0 (Formalism.HermitianLatticesTheory.gmap γ Λ) = Formalism.HermitianLatticesTheory.gmap (hat g) (latL D F0 Λ) := by
  ext p
  rw [Formalism.HermitianLatticesTheory.isomAct_mem_gmap]
  change sumMap D F0 p ∈ Lsub (Formalism.HermitianLatticesTheory.gmap γ Λ) (lf D F0) ↔
    sumMap D F0 ((hat g).symm p) ∈ Lsub Λ (lf D F0)
  obtain ⟨q, rfl⟩ : ∃ q, p = hat g q := ⟨(hat g).symm p, ((hat g).apply_symm_apply p).symm⟩
  rw [LinearEquiv.symm_apply_apply, ← Lsub_gmap hγ Λ]
  refine Lsub_congr D F0 ?_
  rw [← neg_sub]
  exact F0.X.neg_mem (h q)
end GlobalTheory.MeanGenus
