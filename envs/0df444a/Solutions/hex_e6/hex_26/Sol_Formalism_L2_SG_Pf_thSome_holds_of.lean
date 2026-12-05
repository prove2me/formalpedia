-- Prove2me | solution 1 for Formalism.L2.SG.Pf.thSome_holds_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:51:41.941131+00:00
-- url     : https://prove2.me/submissions/2e7b58fa-ccec-4be3-8945-3b20d88d3c78

import Mathlib
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Definitions.hex_fd.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ScalKindPf
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_d4.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThSomePf
import Theorems.hex_e8.hex_db.Thm_Formalism_L2_SG_Pf_AtPt_zhatOM_eq
import Theorems.hex_37.hex_dc.Thm_Formalism_L2_SG_Pf_ThSomePf_cornerSh_mem
import Theorems.hex_10.hex_69.Thm_Formalism_L2_SG_Pf_ThSomePf_detG
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_SG_Pf_ThSomePf_detL
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.ThSomePf
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.LocUnramB Formalism.L2.SG.TermLoc
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Assembly
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
theorem isLo_of_uni' {K : Type} [CommRing K] {n : ℕ} {L : Matrix (Fin n) (Fin n) K} (h : IsLoUni L) : IsLo L :=
  ⟨fun a => (h a a).2 rfl, fun a b hab => (h a b).1 hab⟩
end Assembly
end Formalism.L2.SG.Pf.ThSomePf
end
end
section
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.ThSomePf
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.LocUnramB Formalism.L2.SG.TermLoc
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Assembly
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
theorem isUp_of_uni' {K : Type} [CommRing K] {n : ℕ} {U : Matrix (Fin n) (Fin n) K} (h : IsUpUni U) : IsUp U :=
  ⟨fun a => (h a a).2 rfl, fun a b hab => (h b a).1 hab⟩
end Assembly
end Formalism.L2.SG.Pf.ThSomePf
end
end
section
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.ThSomePf
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.LocUnramB Formalism.L2.SG.TermLoc
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Assembly
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
theorem thSome_of (hA : ∀ p, Agree δ M p) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (Formalism.L2.SG.CntLocal.Tn u)}
    {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (hNR : NormRepElig u u' F0 what₂)
    (hInt : ∀ (γ : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)), EligAt γ w →
      ∀ p a b, Formalism.L2.SG.CntLocal.ZZP (M := M) δ u u' p (zT γ) a b ∈ (M p).R) :
    ThSome M δ u u' F0 what₂ := by
  intro γ w hγ p
  have hex := hNR γ w hγ
  have hn : nrep γ = some hex.choose := dif_pos hex
  obtain ⟨-, -, hL, hU, e⟩ := hex.choose_spec
  have hz : zT γ = ZhatL (lf D F0) hex.choose.2.1 := by unfold zT; rw [hn]
  have hpt : ptT γ = hex.choose.1 := by unfold ptT; rw [hn]
  have hc : IsInCell (ZhatOM (ZhatL (lf D F0) hex.choose.2.1)) hex.choose.1 := ⟨_, _, hL, hU, e⟩
  have hint : ∀ a b, (Formalism.L2.SG.CntLocal.ZZP (M := M) δ u u' p (zT γ) +
      cornerM p (cornerSh δ (D.mem u).A.T (D.mem u').A.T p hex.choose.1)) a b ∈ (M p).R := fun a b => by
    rw [Matrix.add_apply]
    refine (M p).R.add_mem (hInt γ w hγ p a b) ?_
    simp only [cornerM, Matrix.of_apply]
    split_ifs
    · exact cornerSh_mem _ _ p _
    · exact (M p).R.zero_mem
  have hdet : IsUnit (Formalism.L2.SG.CntLocal.ZZP (M := M) δ u u' p (zT γ) +
      cornerM p (cornerSh δ (D.mem u).A.T (D.mem u').A.T p hex.choose.1)).det := by
    rw [hz]
    rcases hsM : (M p).split with _ | g
    · exact detL hA u u' p hsM hex.choose.1 _ _ _ (isLo_of_uni' hL) (isUp_of_uni' hU)
        (by rw [← zhatOM_eq]; exact e)
    · exact detG hA u u' p g hsM hex.choose.1 hc
  show thL M δ (D.mem u).A.T (D.mem u').A.T p (ptT γ) (Formalism.L2.SG.CntLocal.ZZP (M := M) δ u u' p (zT γ)) ≠ none
  rw [hpt]
  unfold thL clsOf
  rw [dif_pos ⟨hint, hdet⟩]
  exact Option.some_ne_none _
end Assembly
end Formalism.L2.SG.Pf.ThSomePf
end
end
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (hA : ∀ p, Agree δ M p) {u u' : D.what₂.Word}
    {F0 : FlagG (VS D) D.R.rS (Formalism.L2.SG.CntLocal.Tn u)} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
    (hNR : NormRepElig u u' F0 what₂)
    (hInt : ∀ (γ : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)), EligAt γ w →
      ∀ p a b, Formalism.L2.SG.CntLocal.ZZP (M := M) δ u u' p (zT γ) a b ∈ (M p).R) :
    ThSome M δ u u' F0 what₂ := by
  exact ThSomePf.thSome_of hA hNR hInt
