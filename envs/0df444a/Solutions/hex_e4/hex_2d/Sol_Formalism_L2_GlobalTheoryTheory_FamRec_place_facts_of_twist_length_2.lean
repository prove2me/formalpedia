-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.place_facts_of_twist_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:53:02.539004+00:00
-- url     : https://prove2.me/submissions/045a5e82-defa-4dc3-b16e-1d2711fa6b7a

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_54.hex_9d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_prBelow_plF
import Theorems.hex_fa.hex_90.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauZ_nonneg
import Theorems.hex_59.hex_a8.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_ioPr_resChar
import Theorems.hex_7d.hex_5c.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauR_famOf
import Theorems.hex_51.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_card_lattice_zero_eq_dual_size
import Theorems.hex_07.hex_1b.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_card_nu
import Theorems.hex_2f.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_span_MramL
import Theorems.hex_a1.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lattice_le_iterated_dual
import Theorems.hex_cf.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_rk_eq_of_commens
import Theorems.hex_68.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lenEq_of
import Theorems.hex_33.hex_89.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_ta_eq
import Theorems.hex_1c.hex_9b.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauZ_off
import Theorems.hex_df.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sgZ_off
import Theorems.hex_9c.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_ioPr_nonneg
import Theorems.hex_5a.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sat
import Theorems.hex_2b.hex_9d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lenN_off
import Theorems.hex_5b.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_T_mem
import Theorems.hex_98.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tau_atT
import Theorems.hex_23.hex_cd.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sign_weight_le
import Theorems.hex_93.hex_c1.Thm_Formalism_BasicNotions_D7_MramL_fg
import Theorems.hex_cd.hex_c4.Thm_Formalism_BasicNotions_D7_ram_slopes
import Theorems.hex_b6.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plB_plF
import Theorems.hex_c7.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plF_plB
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hLT : LenTwist) : PlaceHypothesisOfPlaceSizes := by
  intro D L m A hm hτ hio hio0 hNu hC hAtT hg1 hoff htT hRam hSl hdu hTa hsz
  have hτ0 := tauZ_nonneg L hτ
  have hNI : ∀ u, L.NuLat u ≤ itD L u := fun u => lattice_le_iterated_dual L hτ hAtT hg1 htT u
  have hLen := lenEq_of hLT D L m A hNu hC hτ hNI
  have hdM : ∀ u, (famOf L m A).dM u = (D.duS u : ℝ) := fun u => by
    show (Fintype.card ((D.fm u).lat 0).ι : ℝ) = _
    rw [card_lattice_zero_eq_dual_size]
  refine ⟨fun z _ => hτ0 z, fun z hz => tauZ_off L hz, fun z _ => ioPr_nonneg L hio hio0 z,
    fun z hz z' h => sat L hz z' h, le_of_eq_of_le (ta_eq L hτ) hTa, fun u => ?_⟩
  have hdM0 : (0 : ℝ) < (famOf L m A).dM u := by rw [hdM]; exact_mod_cast hdu u
  refine ⟨D.MramL_fg u, span_MramL u, ((D.fm u).lat_good 0).2.1, ((D.fm u).lat_good 0).2.2, hNI u,
    rk_eq_of_commens L hτ hC hNI u, fun z hz => ⟨sgZ_off L u hz, lenN_off L hτ hoff u hz⟩, (hsz u).1,
    T_mem L u, fun z hz => tau_atT L htT u (Finset.mem_filter.1 hz).2, ?_, fun z hz => ?_, fun z hz => ?_,
    ?_, fun z _ => sign_weight_le L m A hm u z, ?_, ?_, (hsz u).2⟩
  · show (Fintype.card (D.div.Nu u).ι : ℝ) = (famOf L m A).dM u * _
    rw [card_nu, hdM]
    exact hRam u
  · obtain ⟨w, rfl⟩ : ∃ w, z = plF D w := ⟨plB D z, (plF_plB D z).symm⟩
    have hT : D.what₂.places.resChar w ≠ (D.mem u).A.T := by
      intro h
      exact (Finset.mem_sdiff.1 hz).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hz).1, by
        show LChain2.prBelow (plF D w) = (D.mem u).A.T
        rw [prBelow_plF]; exact h⟩)
    rw [hLen u w, hdM, tauR_famOf L m A hτ, plB_plF]
    show (L.lenMN u w : ℝ) ≤ (D.duS u : ℝ) * (L.tau w + ioPr L (LChain2.prBelow (plF D w)))
    rw [prBelow_plF, ioPr_resChar L hio]
    exact (hg1 u w hT).2
  · have hle : (famOf L m A).lenR u z / (famOf L m A).dM u ≤ (famOf L m A).lam u := by
      show (fam0 L m A).lenR u z / (fam0 L m A).dM u ≤
        ((fam0 L m A).ST u).fold max 0 (fun z => (fam0 L m A).lenR u z / (fam0 L m A).dM u)
      exact (Finset.le_fold_max _).2 (Or.inr ⟨z, hz, le_rfl⟩)
    calc (famOf L m A).lenR u z = (famOf L m A).dM u * ((famOf L m A).lenR u z / (famOf L m A).dM u) := by
          field_simp
      _ ≤ (famOf L m A).dM u * (famOf L m A).lam u := mul_le_mul_of_nonneg_left hle hdM0.le
  · show (0 : ℝ) ≤ ((fam0 L m A).ST u).fold max 0 (fun z => (fam0 L m A).lenR u z / (fam0 L m A).dM u)
    exact (Finset.le_fold_max _).2 (Or.inl le_rfl)
  · have h1 := (D.ram_slopes u).1
    have h2 := (hSl u).1
    show ({ D.div.Nu u with L := DV.MramL D u } : HLat D.what₂.LL).mu = ((D.fm u).lat 0).mu - _
    rw [h1, h2]; rfl
  · have h1 := (D.ram_slopes u).2.1
    have h2 := (hSl u).2
    show ({ D.div.Nu u with L := DV.MramL D u } : HLat D.what₂.LL).muMax ≤ ((D.fm u).lat 0).muMax
    rw [h1]; exact h2
end Formalism.L2.GlobalTheoryTheory.FamRec
