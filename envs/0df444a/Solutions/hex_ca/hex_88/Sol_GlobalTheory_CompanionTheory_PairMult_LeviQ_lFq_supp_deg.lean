-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.LeviQ.lFq_supp_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:17:14.266724+00:00
-- url     : https://prove2.me/submissions/ffe8e69d-a56a-4738-8841-26c8b330cf32

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_5d.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegree
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Definitions.hex_6f.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentation
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Theorems.hex_fa.hex_dc.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_cre_ann_ne
import Theorems.hex_50.hex_22.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_lFq_ne
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_add_left
import Theorems.hex_df.hex_43.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_add_right
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_anti
import Theorems.hex_11.hex_ef.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_lift_dm
import Theorems.hex_6b.hex_f6.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_mul
import Theorems.hex_ee.hex_d6.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_smul_right
import Theorems.hex_89.hex_8f.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_sum_right
import Theorems.hex_42.hex_d0.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_bracket_wedge_formula
import Theorems.hex_41.hex_49.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_dm_a
import Theorems.hex_8e.hex_1d.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_dm_c
import Theorems.hex_5c.hex_d6.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviSupp_cre_ann_ne
import Theorems.hex_fd.hex_3a.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviSupp_inU_of_adC
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.LeviQ
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open GlobalTheory.CompanionTheory.RealMult.TorC (br Dm br_mul br_add_left br_add_right br_smul_right br_sum_right br_anti dm_a dm_c bracket_wedge_formula
  br_lift_dm)
variable {E1 E2 : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.CompanionTheory.PairMult.LeviQ
theorem _root_.solution {lev : Fin n → ℕ} {x : Cq n V} (hx : SuppQ (inUL lev) x) (s : Bool) {p q : Fin n}
    (hpq : lev p = lev q) :
    SuppQ (inUL lev) (lFq E1 E2 s p q x) ∧ ∀ j, DegQ j x → DegQ j (lFq E1 E2 s p q x) := by
  constructor
  · intro A hA m hm
    rcases lFq_ne s p q x A hA with h | ⟨t, i, k, hc, h⟩
    · exact hx A h m hm
    · obtain ⟨-, -, h3⟩ := cre_ann_ne (t, i) ((s == t), k) x A h
      by_cases hmk : m = ((s == t), k)
      · subst hmk
        exact GlobalTheory.CompanionTheory.RgCOBlock.LeviSupp.inU_of_adC hpq hc (hx _ h3 (t, i) (Finset.mem_insert_self _ _))
      · exact hx _ h3 m (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hmk, hm⟩))
  · intro j hj A hA
    rcases lFq_ne s p q x A hA with h | ⟨t, i, k, -, h⟩
    · exact hj A h
    · obtain ⟨h1, h2, h3⟩ := cre_ann_ne (t, i) ((s == t), k) x A h
      have hc := hj _ h3
      rw [Finset.card_insert_of_notMem h2, Finset.card_erase_of_mem h1] at hc
      have hpos : 0 < A.card := Finset.card_pos.2 ⟨_, h1⟩
      omega
end GlobalTheory.CompanionTheory.PairMult.LeviQ
