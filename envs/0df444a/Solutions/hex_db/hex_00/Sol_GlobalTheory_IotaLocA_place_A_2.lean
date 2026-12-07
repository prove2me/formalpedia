-- Prove2me | solution 2 for GlobalTheory.IotaLocA.place_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:52:40.964808+00:00
-- url     : https://prove2.me/submissions/30cc3655-d0fd-46d3-93f2-e588ee3901e2

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_9d.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfQ
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerPreimageEqOfLocalInnerLatticeEq
import Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalInnerLatticeEqOfInnerPreimageEq
import Definitions.hex_44.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ApproxGen
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_00.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IoEqOfGraph
import Theorems.hex_db.hex_90.Thm_GlobalTheory_IotaLocA_smul_mem_localLattice
import Theorems.hex_2e.hex_5c.Thm_GlobalTheory_IotaLocA_baseChange_mem_localLattice
import Theorems.hex_d6.hex_cf.Thm_GlobalTheory_IotaLocA_localLattice_mono
import Theorems.hex_f0.hex_ab.Thm_GlobalTheory_IotaLocA_xi_mem
import Theorems.hex_8b.hex_81.Thm_GlobalTheory_IotaLocA_NgX_dec
import Theorems.hex_9a.hex_51.Thm_GlobalTheory_IotaLocA_bcP_X
import Theorems.hex_b3.hex_da.Thm_GlobalTheory_IotaLocA_q_of_g
import Theorems.hex_c7.hex_de.Thm_GlobalTheory_IotaLocA_q_le_NgX
import Theorems.hex_ae.hex_1d.Thm_GlobalTheory_IotaLocA_gsmul_q
import Theorems.hex_02.hex_4b.Thm_GlobalTheory_IotaLocA_g_mem_O
import Theorems.hex_f9.hex_8e.Thm_GlobalTheory_IotaLocA_rep_loc
import Theorems.hex_4f.hex_13.Thm_GlobalTheory_IotaLocA_ngx_step
import Theorems.hex_96.hex_33.Thm_GlobalTheory_IotaLocA_off_step
import Theorems.hex_5b.hex_97.Thm_GlobalTheory_IotaLocA_alg1
import Theorems.hex_ba.hex_c8.Thm_Formalism_FourierDecayAlt_P_S6x6_approx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_2f.hex_16.Thm_GlobalTheory_FrameProj_localLattice_mono
import Theorems.hex_f2.hex_b1.Thm_GlobalTheory_GlobalApprox_approx
import Theorems.hex_c4.hex_6f.Thm_GlobalTheory_HL_StrongApprox_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
open GlobalTheory GlobalTheory.IotaLocA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)
set_option maxHeartbeats 800000
namespace GlobalTheory.IotaLocA
theorem _root_.solution (g : Loc.SplitG (Zd.M p).L) (hs : (Zd.M p).split = some g) {T T' : D.host.E}
    (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T') (f f' : Fin (D.R.rS + 1) → Vp D p)
    (hA : f = fun a => frFac Zd.δ p a • baseChange₂ D p (frame F a)) (hB : f' = fun a => frFac Zd.δ p a • baseChange₂ D p (frame F' a))
    {Λ₁ Λ₂ : LV D} (h₁ : Submodule.IsLattice D.host.E Λ₁) (hL : Lsub Λ₁ F = Lsub Λ₂ F) (hL' : Lsub Λ₁ F' = Lsub Λ₂ F')
    (hG : ∀ l' ∈ Lrep Λ₁ F', ∀ l ∈ Lrep Λ₁ F, l - l' ∈ NgX Λ₁ (gS D) F F' →
      ∃ m' ∈ Lrep Λ₂ F', ∃ m ∈ Lrep Λ₂ F, l' - m' ∈ Xsp F' ∧ l - m ∈ Xsp F ∧ m - m' ∈ NgX Λ₂ (gS D) F F')
    {x x' : Vp D p} (hx : x ∈ lattice₂ D Zd.M p (Lrep Λ₁ F)) (hx' : x' ∈ lattice₂ D Zd.M p (Lrep Λ₁ F'))
    (hd : x - x' ∈ (locH Zd p).smulLat (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp)) (lattice₂ D Zd.M p Λ₁)) :
    ∃ y ∈ lattice₂ D Zd.M p Λ₂, ∃ y' ∈ lattice₂ D Zd.M p Λ₂, x - y ∈ (locH Zd p).X f ∧ x' - y' ∈ (locH Zd p).X f' ∧
      y - y' ∈ (locH Zd p).smulLat (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp)) (lattice₂ D Zd.M p Λ₂) := by
  obtain ⟨l, hl, ⟨w, hw, e⟩, ho⟩ := GlobalTheory.GlobalApprox.approx D Zd p _ x hx
  obtain ⟨l', hl', ⟨w', hw', e'⟩, ho'⟩ := GlobalTheory.GlobalApprox.approx D Zd p _ x' hx'
  have le1 : Lrep Λ₁ F ≤ Λ₁ := inf_le_left
  have le2 : Lrep Λ₁ F' ≤ Λ₁ := inf_le_left
  have hN : l - l' ∈ NgX Λ₁ (gS D) F F' :=
    ngx_step Zd p g hs F F' h₁ (localLattice_mono Zd p le1 hw) (localLattice_mono Zd p le2 hw') e e'
      (fun q hq => off_step Zd q F F' le1 (ho q hq)) (fun q hq => off_step Zd q F F' le2 (ho' q hq))
      (q_le_NgX Zd p g hs F F' hd)
  obtain ⟨m', hm', m, hm, d', d, hN₂⟩ := hG l' hl' l hl hN
  obtain ⟨lam, hlam, ξ, hξ, ξ', hξ', heq⟩ := NgX_dec hN₂
  have hξX : ξ ∈ Xsp F := (Submodule.mem_inf.1 hξ).2
  have hξX' : ξ' ∈ Xsp F' := (Submodule.mem_inf.1 hξ').2
  obtain ⟨v, hv, c⟩ := rep_loc Zd p F f hA hL hw
  obtain ⟨v', hv', c'⟩ := rep_loc Zd p F' f' hB hL' hw'
  have hvv : m - ξ - (m' + ξ') = ((gS D : ℕ) : D.host.E) • lam := by
    rw [show m - ξ - (m' + ξ') = (m - m') - ξ - ξ' by abel, heq]; abel
  refine ⟨baseChange₂ D p (m - ξ) - (D.s.atP p).ιE ((gS D : ℕ) : D.host.E) • v,
    sub_mem (baseChange_mem_localLattice Zd (sub_mem (Submodule.mem_inf.1 hm).1 (xi_mem hξ)) p) (smul_mem_localLattice Zd p (g_mem_O p) hv),
    baseChange₂ D p (m' + ξ') - (D.s.atP p).ιE ((gS D : ℕ) : D.host.E) • v',
    sub_mem (baseChange_mem_localLattice Zd (add_mem (Submodule.mem_inf.1 hm').1 (xi_mem hξ')) p) (smul_mem_localLattice Zd p (g_mem_O p) hv'), ?_, ?_, ?_⟩
  · have e4 : x - (baseChange₂ D p (m - ξ) - (D.s.atP p).ιE ((gS D : ℕ) : D.host.E) • v) =
        baseChange₂ D p ((l - m) + ξ) - (D.s.atP p).ιE ((gS D : ℕ) : D.host.E) • (w - v) := by
      rw [map_sub, map_add, map_sub]; exact (alg1 _ _ _ _ _ _ _ e).1
    rw [e4]
    exact sub_mem (bcP_X Zd p F f hA (add_mem d hξX)) (Submodule.smul_mem _ _ c)
  · have e4 : x' - (baseChange₂ D p (m' + ξ') - (D.s.atP p).ιE ((gS D : ℕ) : D.host.E) • v') =
        baseChange₂ D p ((l' - m') - ξ') - (D.s.atP p).ιE ((gS D : ℕ) : D.host.E) • (w' - v') := by
      rw [map_add, map_sub, map_sub]; exact (alg1 _ _ _ _ _ _ _ e').2
    rw [e4]
    exact sub_mem (bcP_X Zd p F' f' hB (sub_mem d' hξX')) (Submodule.smul_mem _ _ c')
  · have e4 : (baseChange₂ D p (m - ξ) - (D.s.atP p).ιE ((gS D : ℕ) : D.host.E) • v) - (baseChange₂ D p (m' + ξ') - (D.s.atP p).ιE ((gS D : ℕ) : D.host.E) • v') =
        baseChange₂ D p (m - ξ - (m' + ξ')) - (D.s.atP p).ιE ((gS D : ℕ) : D.host.E) • v + (D.s.atP p).ιE ((gS D : ℕ) : D.host.E) • v' := by
      rw [map_sub (baseChange₂ D p) (m - ξ) (m' + ξ')]; abel
    rw [e4, hvv]
    exact add_mem (sub_mem (q_of_g Zd p g hs hlam) (gsmul_q Zd p g hs hv)) (gsmul_q Zd p g hs hv')
end GlobalTheory.IotaLocA
