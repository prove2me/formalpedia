-- Prove2me | solution 1 for GlobalTheory.RepsCompare.isLatReps_of_isAdReps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:48:53.667496+00:00
-- url     : https://prove2.me/submissions/979620ee-a77a-45aa-9118-7eabf7fb1275

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_e6.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SublevelSplitting
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSplitPlaceOfSplitPl
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Theorems.hex_a0.hex_4b.Thm_GlobalTheory_RepsCompare_isTransl_iff
import Theorems.hex_5e.hex_8e.Thm_GlobalTheory_RepsCompare_mulVec_mem_hat
import Theorems.hex_85.hex_e1.Thm_GlobalTheory_RepsCompare_isLattice_hLat
import Theorems.hex_b3.hex_ec.Thm_GlobalTheory_RepsCompare_dualL_hLat
import Theorems.hex_9e.hex_2c.Thm_GlobalTheory_RepsCompare_exists_commens
import Theorems.hex_aa.hex_03.Thm_GlobalTheory_AdLat_Translate_mulVec_mem_hat
import Theorems.hex_b7.hex_b2.Thm_GlobalTheory_Member_RatElt_rational_elements
import Theorems.hex_cf.hex_d8.Thm_GlobalTheory_PrincInLevel_eq_latC
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RepsCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
open GlobalTheory.AdLat GlobalTheory.UnRep GlobalTheory.UnRep.FullReps GlobalTheory.Member
variable {D : D7}
namespace GlobalTheory.RepsCompare
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Lat V} (hβ : IsSDFrame V β Λ 1)
    (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) {J' : Subgroup (Bridge.Gf V)} (hle : J' ≤ (levEnv V β L).J) {bad n : ℕ}
    {h : Fin n → Bridge.Gf V} {Lh : Fin n → Lat V} {gam : Fin n → ℕ} (H : IsAdReps V Λ J' bad h Lh gam) :
    IsLatReps V Λ bad Lh := by
  obtain ⟨h1, h2, h3, -⟩ := H
  have hL : ∀ a, Lh a = Bridge.hLat V (h a) := fun a => (isTransl_iff hβ _ _).1 (h3 a)
  refine ⟨fun a => ?_, fun g M hM => ?_⟩
  · rw [hL, GlobalTheory.PrincInLevel.eq_latC hβ]
    exact ⟨isLattice_hLat V _, dualL_hLat V _, exists_commens V bad _ (h2 a)⟩
  · obtain ⟨a, ⟨γ, k, rfl⟩, -⟩ := h1 g
    obtain ⟨γ', hγ', e⟩ := γ.2
    have hr : IsRat V γ.1 γ' := e.symm
    refine ⟨a, γ', hγ', fun x => ?_⟩
    rw [h3 a, hM]
    have e1 : (finHom V γ.1).1 *ᵥ fv D.host.F x = fv D.host.F (γ'.1 *ᵥ x) :=
      ((RatElt.rational_elements D V).2.2.2.2 _ _ hr).1 x
    change ((h a).1⁻¹).1 *ᵥ fv D.host.F x ∈ hat D.host.F _ ↔
      ((finHom V γ.1 * (h a).1 * k.1.1)⁻¹).1 *ᵥ fv D.host.F (γ'.1 *ᵥ x) ∈ hat D.host.F _
    rw [← e1, Matrix.mulVec_mulVec, ← Units.val_mul,
      show (finHom V γ.1 * (h a).1 * k.1.1)⁻¹ * finHom V γ.1 = k.1.1⁻¹ * (h a).1⁻¹ by group, Units.val_mul,
      ← Matrix.mulVec_mulVec]
    refine ⟨fun hx => mulVec_mem_hat hβ L (inv_mem (hle k.2)) hx, fun hx => ?_⟩
    have := mulVec_mem_hat hβ L (hle k.2) hx
    rwa [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at this
end GlobalTheory.RepsCompare
