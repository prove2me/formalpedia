-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KunGlue.MvSum.bij_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:59:34.54748+00:00
-- url     : https://prove2.me/submissions/d30e3647-b40f-411c-852b-631f7b64ae0e

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_58.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftedComplexCohomologyStatement
import Definitions.hex_c9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectSumComplexCohomologyStatement
import Definitions.hex_84.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectSumSystemDescendsStatement
import Definitions.hex_13.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftedSystemDescendsStatement
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Definitions.hex_59.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftSumDifferentialCompat
import Theorems.hex_d4.hex_94.Thm_GlobalTheory_CompanionTheory_KunGlue_MvSum_shIn_d
import Theorems.hex_26.hex_7e.Thm_GlobalTheory_CompanionTheory_KunGlue_MvSum_exists_P
import Theorems.hex_95.hex_f4.Thm_GlobalTheory_CompanionTheory_KunGlue_MvSum_g_cocycle
import Theorems.hex_05.hex_79.Thm_CrystallineSemistableComparison_Auxff_cls_congr
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls
import Theorems.hex_25.hex_ae.Thm_GlobalTheory_CompanionTheory_ConeKillC_cls_congr
import Theorems.hex_2e.hex_e7.Thm_GlobalTheory_CompanionTheory_ConeKillC_cls_surj
import Theorems.hex_b6.hex_e4.Thm_GlobalTheory_CompanionTheory_ConeKillC_mapH_cls
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunGlue GlobalTheory.CompanionTheory.KunGlue.MvSum
variable {K : Type} [Field K]
variable {I : Type 1} [DecidableEq I]
variable (k : I → ℕ) (ς : I → ℤˣ) (C : I → Cx.{1} K) (n : ℕ)
variable {D : Cx.{1} K} (g : ∀ (u : I) {m n : ℕ}, m + k u = n → (C u).X m →ₗ[K] D.X n)
  (hg : ∀ (u : I) {m n : ℕ} (h : m + k u = n) (h' : m + 1 + k u = n + 1) (x : (C u).X m),
    D.d n (g u h x) = (ς u : ℤ) • g u h' ((C u).d m x))
namespace GlobalTheory.CompanionTheory.KunGlue.MvSum
theorem _root_.solution : Function.Bijective ((sumHom fun u => shHom (ς u) (g u) (hg u)).mapH n) ↔
    ∃ e : (⨁ v : Ix k n, (C v.1.1).H v.1.2) ≃ₗ[K] D.H n,
      ∀ (v : Ix k n) (x : (C v.1.1).X v.1.2) (hx : (C v.1.1).d v.1.2 x = 0)
        (hz : D.d n (g v.1.1 v.2 x) = 0),
        e (DirectSum.lof K (Ix k n) (fun v => (C v.1.1).H v.1.2) v ((C v.1.1).cls x hx)) =
          D.cls (g v.1.1 v.2 x) hz := by
  obtain ⟨P, hP⟩ := exists_P k ς C n
  have key : ∀ (v : Ix k n) (x : (C v.1.1).X v.1.2) (hx : (C v.1.1).d v.1.2 x = 0)
      (hz : D.d n (g v.1.1 v.2 x) = 0),
      (sumHom fun u => shHom (ς u) (g u) (hg u)).mapH n
        (P (DirectSum.lof K (Ix k n) (fun v => (C v.1.1).H v.1.2) v ((C v.1.1).cls x hx))) =
        D.cls (g v.1.1 v.2 x) hz := by
    intro v x hx hz
    have hw : (Dsum fun u => Sh (ς u) (k u) (C u)).d n
        (DirectSum.lof K I (fun u => (Sh (ς u) (k u) (C u)).X n) v.1.1 (shIn (ς v.1.1) (C v.1.1) v.2 x)) = 0 := by
      change DirectSum.lmap _ _ = 0
      rw [DirectSum.lmap_lof, shIn_d _ _ _ _ hx, map_zero]
    have hf : (sumHom fun u => shHom (ς u) (g u) (hg u)).f n
        (DirectSum.lof K I (fun u => (Sh (ς u) (k u) (C u)).X n) v.1.1 (shIn (ς v.1.1) (C v.1.1) v.2 x)) =
        g v.1.1 v.2 x := by
      rw [sumHom_lof]
      exact psi_eq (ς v.1.1) (g v.1.1) v.2 _
    rw [hP v x hx hw, CrystallineSemistableComparison.P.mapH_cls _ _ _ _ (by rw [hf]; exact hz)]
    exact GlobalTheory.CompanionTheory.ConeKillC.cls_congr _ hf _ _
  constructor
  · intro hb
    refine ⟨P.trans (LinearEquiv.ofBijective _ hb), fun v x hx hz => ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]
    exact key v x hx hz
  · rintro ⟨e, he⟩
    have hEq : ((sumHom fun u => shHom (ς u) (g u) (hg u)).mapH n) ∘ₗ P.toLinearMap = e.toLinearMap := by
      refine DirectSum.linearMap_ext K fun v => LinearMap.ext fun y => ?_
      obtain ⟨x, hx, rfl⟩ := GlobalTheory.CompanionTheory.ConeKillC.cls_surj _ _ y
      have hz := g_cocycle k ς C g hg v.1.1 v.2 x hx
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [key v x hx hz, he v x hx hz]
    have hb : Function.Bijective (((sumHom fun u => shHom (ς u) (g u) (hg u)).mapH n) ∘ P) := by
      have : (((sumHom fun u => shHom (ς u) (g u) (hg u)).mapH n) ∘ P) = e := by
        funext y
        exact LinearMap.congr_fun hEq y
      rw [this]
      exact e.bijective
    exact (Function.Bijective.of_comp_iff _ P.bijective).1 hb
end GlobalTheory.CompanionTheory.KunGlue.MvSum
