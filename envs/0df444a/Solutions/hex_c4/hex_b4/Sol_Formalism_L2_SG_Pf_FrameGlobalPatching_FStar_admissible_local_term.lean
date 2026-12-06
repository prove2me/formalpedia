-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.admissible_local_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:53:09.939957+00:00
-- url     : https://prove2.me/submissions/e6bb7b19-b121-478f-87a8-0c008fadd8e0

import Mathlib
import Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
import Definitions.hex_25.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowLatOfMove
import Definitions.hex_04.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInB
import Definitions.hex_9f.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AdmissibleLocalPartner
import Theorems.hex_0b.hex_b4.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_typed_data
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_09.hex_d8.Thm_Formalism_L2_SG_Pf_BBTie_bt_g_mem_iff
import Theorems.hex_46.hex_fa.Thm_Formalism_L2_SG_Pf_BBTie_bt_q_ne
import Theorems.hex_d1.hex_c1.Thm_Formalism_L2_SG_Pf_BBTie_bt_typed_Mle
import Theorems.hex_07.hex_43.Thm_Formalism_L2_SG_Pf_BBTie_bt_typed_O
import Theorems.hex_28.hex_24.Thm_Formalism_L2_SG_Pf_BBTie_bt_typed_frFac
import Theorems.hex_3a.hex_e4.Thm_Formalism_L2_SG_Pf_LocalDenominators_hO
import Theorems.hex_ce.hex_bf.Thm_Formalism_L2_SG_Pf_locDiffC_holds
import Theorems.hex_cb.hex_f5.Thm_Formalism_L2_SG_Pf_locEqC_holds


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.BBTie Formalism.L2.SG.Pf.GeneratorChange
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution {u u' : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
    (hR : IsRowLat D F0 Λ) (hA : IsAdmissible Λ (gS D) (lf D F0) F') (g : Loc.SplitG (Zd.M p).L)
    (hg : (Zd.M p).split = some g) :
    (locH Zd p).Admissible g (locTerm Zd p Λ (lf D F0) F' (Tu D u) (Tu D u')) := by
  have hE := Formalism.L2.SG.Pf.locEqC_holds D Zd
  have hD := Formalism.L2.SG.Pf.locDiffC_holds D Zd
  have hFix := hR.2.1
  have hΛfg : Λ.FG := hFix.1.fg
  obtain ⟨sg, hs, hgq, -⟩ := typed_data Zd p g hg
  have hin : Loc.resChar p ∈ ({D.host.g 0, D.host.g 1} : Finset ℕ) := by rw [← D.s_split p, hs]; rfl
  have hgP : ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.E),
      P.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = p.asIdeal → (gS D : 𝓞 D.host.E) ∈ P.asIdeal :=
    fun P hP => (bt_g_mem_iff p P hP).2 hin
  have hφ := bt_typed_frFac Zd hE hD p F0 Λ hΛfg hR.2.2 hFix.2.2.2 hgP
  have hO := bt_typed_O Zd hD p F0 Λ F' (Tu D u) (Tu D u') hR.2.2 sg hs hφ
  have hξ : AdmWit Λ (gS D) (lf D F0) F' (admXi D Λ (lf D F0) F') := by
    unfold admXi; rw [dif_pos hA]; exact hA.choose_spec
  have hMΛ := bt_typed_Mle Zd hE p F0 Λ F' hΛfg hFix.2.2.1 hξ hgP
  intro b
  have hmem : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((g.q : (D.s.atP p).Fp)⁻¹) •
      ((locTerm Zd p Λ (lf D F0) F' (Tu D u) (Tu D u')).f' b - (locTerm Zd p Λ (lf D F0) F' (Tu D u) (Tu D u')).f b)
        ∈ lattice₂ D Zd.M p Λ := by
    apply hMΛ
    rw [← hO, hgq]
    exact Submodule.subset_span (Or.inr ⟨b, rfl⟩)
  have e : (locTerm Zd p Λ (lf D F0) F' (Tu D u) (Tu D u')).f' b - (locTerm Zd p Λ (lf D F0) F' (Tu D u) (Tu D u')).f b =
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp) •
      (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((g.q : (D.s.atP p).Fp)⁻¹) •
        ((locTerm Zd p Λ (lf D F0) F' (Tu D u) (Tu D u')).f' b - (locTerm Zd p Λ (lf D F0) F' (Tu D u) (Tu D u')).f b)) := by
    rw [smul_smul, ← map_mul, mul_inv_cancel₀ (bt_q_ne Zd p g), map_one, one_smul]
  rw [e]
  exact Submodule.subset_span ⟨_, hmem, rfl⟩
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
