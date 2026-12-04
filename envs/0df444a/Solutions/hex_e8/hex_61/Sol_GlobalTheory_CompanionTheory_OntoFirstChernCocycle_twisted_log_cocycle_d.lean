-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoFirstChernCocycle.twisted_log_cocycle_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:44:41.827961+00:00
-- url     : https://prove2.me/submissions/0f0d6612-28ec-419d-b756-69846eb817ae

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
import Definitions.hex_bd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLogCocycleD
import Theorems.hex_d0.hex_c3.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_hab1
import Theorems.hex_5d.hex_c1.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_J_le
import Theorems.hex_64.hex_3e.Thm_GlobalTheory_CompanionTheory_ConeUnit_r_sub_mem
import Theorems.hex_36.hex_97.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_d_dl
import Theorems.hex_bc.hex_53.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_rU_tw
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.ConeUnit
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoFirstChernCocycle
variable {K : Type} [CommRing K] {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of K)}
variable {Cc : Type 1} [Category.{0} Cc] (g : Cc ⥤ Thick (smFun Y q))
variable {g} {D : E.LineData Y}
namespace GlobalTheory.CompanionTheory.OntoFirstChernCocycle
theorem _root_.solution (Λ : CLiftK g D) (f : CH.Cn (sq (a1 g) (a2 g)) 2)
    (hval : ∀ s, (show sqM (a1 g) (a2 g) _ from f s).1 =
      Ideal.Quotient.mk _ ((Λ.r s : (g.obj (s.obj (Fin.last 2))).B) - 1)) (t : ∀ c, ((HH g).obj c)ˣ)
    (hW : ∀ {c c' : Cc} (φ : c ⟶ c'), ((tw (fun φ => wΛ Λ φ) t φ : ((HH g).obj c')ˣ) : (HH g).obj c') - 1 ∈ (a1 g).S c') :
    CH.d (sq (a1 g) (a2 g)) 1 (dl (a1 g) (a2 g) (fun φ => tw (fun φ => wΛ Λ φ) t φ) hW) = f := by
  funext s
  have hr : ((rU (fun φ => tw (fun φ => wΛ Λ φ) t φ) s : ((HH g).obj (s.obj (Fin.last 2)))ˣ) : (HH g).obj (s.obj (Fin.last 2))) - 1 ∈
      (a1 g).S (s.obj (Fin.last 2)) := by
    rw [rU_tw]
    exact J_le g _ (r_sub_mem Λ (s.map' 0 1) (s.map' 1 2) (s.map' 0 2) (s.map'_comp 0 1 2))
  rw [d_dl (a1 g) (a2 g) (hab1 g) _ hW s hr]
  refine Subtype.ext ((?_ : _ = _).trans (hval s).symm)
  change Ideal.Quotient.mk _ _ = _
  rw [rU_tw]
  rfl
end GlobalTheory.CompanionTheory.OntoFirstChernCocycle
