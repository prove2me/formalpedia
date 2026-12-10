-- Prove2me | solution 1 for GlobalTheory.ValSchur.IsFock.pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T12:48:48.088939+00:00
-- url     : https://prove2.me/submissions/547bd2d5-c8b7-434e-b647-ebcaf2eb1d91

import Mathlib
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_8a.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValCPf
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_80.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RieszEigenvectorSesquilinearFunctionSpace
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_59.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitOfUnitary
import Theorems.hex_51.hex_c0.Thm_GlobalTheory_ValSchur_nfAll_pos
import Theorems.hex_5d.hex_0c.Thm_Formalism_HermitianLattices_Ext_L3_StandardSymmetricSums_exists_coord
import Theorems.hex_22.hex_a5.Thm_Formalism_L2_Forms_ValTied_exists_isON
import Theorems.hex_d1.hex_98.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_exists_coord
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.Forms Matrix MeasureTheory MvPolynomial
open Formalism.REAL (fockF)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ValSchur
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {G : ι → Matrix (Fin n) (Fin n) ℂ}
variable {lam : ι → DomWeight n} {ip ip' : (Frames G → ℂ) → (Frames G → ℂ) → ℂ}
namespace GlobalTheory.ValSchur
namespace IsFock
theorem _root_.solution (hG : ∀ τ, (G τ).PosDef) (h : IsFock G lam ip) {f : Frames G → ℂ}
    (hf : f ∈ ValC G lam) (h0 : f ≠ 0) : ∃ r : ℝ, 0 < r ∧ ip f f = (r : ℂ) := by
  obtain ⟨o, ho⟩ := exists_isON hG
  obtain ⟨P, hP, rfl⟩ := exists_coord lam o hf
  rw [h o ho P hP P hP]
  exact nfAll_pos lam fun e => h0 (by rw [e, map_zero])
end IsFock
end GlobalTheory.ValSchur
