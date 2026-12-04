-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_typed_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:01:54.920322+00:00
-- url     : https://prove2.me/submissions/2b86ba97-e7fe-44f5-89d6-1d3b6a0beddb

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_09.hex_d8.Thm_Formalism_L2_SG_Pf_BBTie_bt_g_mem_iff
import Theorems.hex_28.hex_24.Thm_Formalism_L2_SG_Pf_BBTie_bt_typed_frFac
import Theorems.hex_07.hex_43.Thm_Formalism_L2_SG_Pf_BBTie_bt_typed_O
import Theorems.hex_d1.hex_c1.Thm_Formalism_L2_SG_Pf_BBTie_bt_typed_Mle
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D)
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (hE : LocEqC D Z) (hD : LocDiffC D Z) (p : PlF D) {u u' : D.what₂.Word}
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (hR : IsRowLat D F0 Λ) (hPD : PD D Λ (lf D F0) u' F')
    (g : Loc.SplitG (Z.M p).L) (hg : (Z.M p).split = some g) (b : Fin (D.R.rS + 1)) :
    algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((g.q : (D.s.atP p).Fp)⁻¹) •
      ((locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f' b - (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f b)
        ∈ lattice₂ D Z.M p Λ := by
  have hFix := hR.2.1
  have hΛfg : Λ.FG := hFix.1.fg
  have hagree := (Z.agree p).2.2.2.2.2
  obtain ⟨sg, hs, hgq⟩ : ∃ sg, (D.s.atP p).split = some sg ∧ g.q = sg.q := by
    rcases hs : (D.s.atP p).split with _ | sg
    · rw [hg, hs] at hagree; exact hagree.elim
    · rw [hg, hs] at hagree; exact ⟨sg, rfl, hagree.2⟩
  have hin : Loc.resChar p ∈ ({D.host.g 0, D.host.g 1} : Finset ℕ) := by rw [← D.s_split p, hs]; rfl
  have hgP : ∀ P : HeightOneSpectrum (𝓞 D.host.E),
      P.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = p.asIdeal → (gS D : 𝓞 D.host.E) ∈ P.asIdeal :=
    fun P hP => (bt_g_mem_iff p P hP).2 hin
  have hφ := bt_typed_frFac Z hE hD p F0 Λ hΛfg hR.2.2 hFix.2.2.2 hgP
  have hO := bt_typed_O Z hD p F0 Λ F' (Tu D u) (Tu D u') hR.2.2 sg hs hφ
  have hξ : AdmWit Λ (gS D) (lf D F0) F' (admXi D Λ (lf D F0) F') := by
    unfold admXi; rw [dif_pos hPD.2.1]; exact hPD.2.1.choose_spec
  have hMΛ := bt_typed_Mle Z hE p F0 Λ F' hΛfg hFix.2.2.1 hξ hgP
  apply hMΛ
  rw [← hO, hgq]
  exact Submodule.subset_span (Or.inr ⟨b, rfl⟩)
end Formalism.L2.SG.Pf.BBTie
