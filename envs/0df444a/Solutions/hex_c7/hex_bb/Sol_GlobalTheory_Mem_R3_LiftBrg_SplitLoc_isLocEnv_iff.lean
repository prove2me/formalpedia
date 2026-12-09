-- Prove2me | solution 1 for GlobalTheory.Mem.R3.LiftBrg.SplitLoc.isLocEnv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:37:40.459476+00:00
-- url     : https://prove2.me/submissions/89aafff9-8248-431e-a471-22168ac6841c

import Mathlib
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_9a.hex_6f.Def_Formalism_LocalToGlobal_Columns_MtHeckeSum
import Definitions.hex_24.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitHeckeElementLabelZerosThenNegOnes
import Definitions.hex_19.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharEqOneInertPrimeOffLevel
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_f1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceSupportLevelStandardCoordinates
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ee.hex_21.Thm_GlobalTheory_CMPrimeIdele_exists_comp
import Theorems.hex_07.hex_37.Thm_GlobalTheory_HeckeDual_suppF_iff
import Theorems.hex_8a.hex_de.Thm_GlobalTheory_HeckeKeep_suppF_iff
import Theorems.hex_1b.hex_ab.Thm_GlobalTheory_HeckeRowsCompare_fin_lift
import Theorems.hex_39.hex_ab.Thm_GlobalTheory_HeckeRowsCompare_mem_locGrp
import Theorems.hex_ac.hex_00.Thm_GlobalTheory_HeckeRowsCompare_suppF_iff
import Theorems.hex_82.hex_07.Thm_GlobalTheory_Hk3Split_isLabElt_of_isTEnv
import Theorems.hex_18.hex_77.Thm_GlobalTheory_Hk3_SplitMatch_exists_isIdemAt
import Theorems.hex_b8.hex_91.Thm_GlobalTheory_IdemPrime_exists_isIdemAt
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_2c.hex_99.Thm_GlobalTheory_IdemSupport_of_isPrimeIdem
import Theorems.hex_42.hex_48.Thm_GlobalTheory_LocEltLocal_locAt_of_isLocElt
import Theorems.hex_a2.hex_82.Thm_GlobalTheory_Mem_R3_LiftInertChi_locAt_of_isLocElt
import Theorems.hex_11.hex_e2.Thm_GlobalTheory_MovedIdem_exists_isIdemAt
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
open GlobalTheory.Mem.R3.LiftBrg
set_option maxHeartbeats 2000000
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftBrg GlobalTheory.Mem.R3.LiftBrg.SplitLoc
namespace GlobalTheory.Mem.R3.LiftBrg.SplitLoc
theorem _root_.solution {D : D7} (V : HSp D) {Pl0 : Type} (pl : Pl0 → Pl D.host.E) (ok : Set Pl0) (i : ok × ℕ)
    (x : Bridge.Gf V) (hs : Formalism.HermitianLatticesTheory.conjIdeal (K := D.host.E) (pl i.1).asIdeal ≠ (pl i.1).asIdeal) :
    isLocEnv V pl ok i x ↔ GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert.LocAt V ((pl i.1).under (𝓞 D.host.F)) x := by
  constructor
  · intro h
    exact GlobalTheory.Mem.R3.LiftInertChi.locAt_of_isLocElt V _ x ((GlobalTheory.Hk3Split.isLabElt_of_isTEnv V pl ok i x).2.1 h)
  · intro h
    obtain ⟨e, he⟩ := GlobalTheory.MovedIdem.exists_isIdemAt (D := D) (pl i.1) hs
    obtain ⟨α, hα, hfin⟩ := GlobalTheory.HeckeRowsCompare.fin_lift V x
    have hI : IsPrimeIdem (pl i.1) e (e + cA D e) := Or.inl ⟨he, rfl⟩
    obtain ⟨Φ, hΦ⟩ := GlobalTheory.IdemSupport.exists_comp D
    obtain ⟨-, ε, hε, hf⟩ := GlobalTheory.IdemSupport.of_isPrimeIdem hΦ hI
    refine ⟨e, α, he, hα, ?_, ?_⟩
    · show SuppF V (e + cA D e) α
      rw [hf, GlobalTheory.HeckeRowsCompare.suppF_iff V hε hα, hfin, GlobalTheory.HeckeRowsCompare.mem_locGrp]
      exact h
    · rw [← hfin]
      rfl
end GlobalTheory.Mem.R3.LiftBrg.SplitLoc
