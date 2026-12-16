-- Prove2me | solution 1 for GlobalTheory.MiTop.Scale.top_keeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:50:15.704551+00:00
-- url     : https://prove2.me/submissions/ba3e0bc5-51c8-4f25-ad44-e23ae22f8640

import Mathlib
import Definitions.hex_27.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MemLineIff
import Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAdjYZeroMulVec
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNatMulSelfDualLatticeAtPlaceIntegral
import Definitions.hex_c2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSmulIntegralMem
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntOfKeeps
import Theorems.hex_0c.hex_4a.Thm_GlobalTheory_MiTop_Scale_rank_one
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_ff.hex_8b.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_conj
import Theorems.hex_cc.hex_bf.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_conj
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_0d.hex_cd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_rank_one
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a2.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_conj
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_d4.Thm_Formalism_L2_Th1_F_ThetaZeroHermitianLemmas_herm_conj
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_8e.hex_57.Thm_Formalism_NG_IdemLiftAlt_mul_mem_left
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_37.hex_cc.Thm_GlobalTheory_Core_SBesLevi_rat_mulVec
import Theorems.hex_e4.hex_47.Thm_GlobalTheory_FinPl_LatMem_mem_idAt_iff
import Theorems.hex_2a.hex_86.Thm_GlobalTheory_FinPl_LatMem_mem_latO_iff
import Theorems.hex_1f.hex_a6.Thm_GlobalTheory_GoodPos_herm_conj
import Theorems.hex_08.hex_9e.Thm_GlobalTheory_GoodPos_herm_kap
import Theorems.hex_d9.hex_7e.Thm_GlobalTheory_GoodPos_herm_rat
import Theorems.hex_ef.hex_c1.Thm_GlobalTheory_GoodPos_herm_smul
import Theorems.hex_a4.hex_49.Thm_GlobalTheory_GoodPos_ratV_smul
import Theorems.hex_94.hex_62.Thm_GlobalTheory_GoodPos_rat_mulVec
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_IwaPlace_LocSD_hermAt_mem_idAt
import Theorems.hex_b4.hex_58.Thm_GlobalTheory_IwaPlace_LocSD_isSDAt_latV
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_29.hex_4c.Thm_GlobalTheory_SelfCube_herm_conj
import Theorems.hex_ef.hex_db.Thm_GlobalTheory_UnRep_ReflStep_herm_conj
import Theorems.hex_a1.hex_d2.Thm_PI_PolynomialProperness_CoreW_herm_conj
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_18.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_herm_conj
import Theorems.hex_25.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Matrix ValuativeRel IsLocalRing
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.FinPlLoc GlobalTheory.IwaPlace NumberField Filter
open GlobalTheory.GoodPos
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.Scale
variable {D : D7}
namespace GlobalTheory.MiTop.Scale
theorem _root_.solution {L L'' S : HSp D} (τ : Matrix (Fin L.rank) (Fin L''.rank) D.host.E) {ζ : Fin L.rank → D.host.E}
    {ζ₀ : Fin L''.rank → D.host.E} {lam : D.host.E} (hτ : τ *ᵥ ζ₀ = lam • ζ)
    {LL : Lat L} {LZ : Lat L''} {LS : Lat S} (hLL : IsSelfDualC L LL) (hLZ : IsSelfDualC L'' LZ)
    (hLS : IsSelfDualC S LS) {x : Pl D} {α : (AE D)ˣ}
    (hα : ∀ (S : HSp D) (L : Lat S) y, y ∈ latA S L (· = x) ↔ ((α⁻¹ : (AE D)ˣ) : AE D) • y ∈ latV S L (· = x))
    (hμ : ∀ a ∈ idAt D (· = x), a • ratV ζ₀ ∈ latV L'' LZ (· = x) ↔ a ∈ intAt D (· = x))
    (hk : ∀ w ∈ latO S L'' (LS : Set _) (LZ : Set _) (· = x), kap τ S w ∈ latO L S (LL : Set _) (LS : Set _) (· = x)) {e : AE D}
    (hl : (e * idem D (· = x)) • ratV ζ ∈ latV L LL (· = x)) :
    ∀ s' ∈ latV S LS (· = x), (((α⁻¹ : (AE D)ˣ) : AE D) * incA D (-D.host.xi0⁻¹) * e * cA D α * cA D (incA D lam) *
      incA D (star ζ ⬝ᵥ L.gram *ᵥ ζ)) • s' ∈ latV S LS (· = x) := fun s' hs' => by
  have hsd := LocSD.isSDAt_latV D S LS x hLS
  generalize ht : ((α⁻¹ : (AE D)ˣ) : AE D) * incA D (-D.host.xi0⁻¹) * e * cA D α * cA D (incA D lam) *
      incA D (star ζ ⬝ᵥ L.gram *ᵥ ζ) = t
  refine (hsd.2.2 (t • s') fun i => Ideal.mul_mem_left _ _ (hsd.1 s' hs' i)).2 fun s hs => ?_
  obtain ⟨w, hwO, hw⟩ := rank_one hLZ hLS (hα _ _) hμ hs'
  have h1 := (hα _ _ _).1 (((LatMem.mem_latO_iff D L S LL LS hLL hLS _ _).1 (hk w hwO)).2 _ hl)
  have h2 := (hsd.2.2 _ (hsd.1 _ h1)).1 h1 s hs
  have e1 := herm_smul S ((α⁻¹ : (AE D)ˣ) : AE D) 1
    ((show Matrix (Fin S.rank) (Fin L.rank) (AE D) from kap τ S w) *ᵥ (e * idem D (· = x)) • ratV ζ) s
  rw [one_smul] at e1
  rw [e1, herm_kap, hw, mulVec_smul, rat_mulVec, hτ, ratV_smul, smul_smul, herm_smul, herm_rat] at h2
  have e2 := herm_smul S t 1 s' s
  rw [one_smul] at e2
  have e3 := (mem_idAt_iff _ _).1 (LocSD.hermAt_mem_idAt (hsd.1 s' hs') s)
  rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_one, herm_conj] at h2
  rw [e2, RingHom.map_one, ← ht]
  refine (iff_of_eq (congrArg (· ∈ _) ?_)).1 h2
  linear_combination (((α⁻¹ : (AE D)ˣ) : AE D) * incA D (-D.host.xi0⁻¹) * e * cA D α * cA D (incA D lam) *
    incA D (star ζ ⬝ᵥ L.gram *ᵥ ζ)) * e3
end GlobalTheory.MiTop.Scale
