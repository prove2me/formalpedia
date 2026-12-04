-- Prove2me | solution 1 for P2M_GlobalTheory_OneMapRefCompare_adC__leftInv_30831787cd93
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:18.313983+00:00
-- url     : https://prove2.me/submissions/91f8e478-06ee-4a5c-8930-a50b16341dfb

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_81.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_RationalLaws_RationalAdjointLaw
import Definitions.hex_d4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstOfConstOnDictLat
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Definitions.hex_e9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffRoots
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Definitions.hex_01.hex_f3.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OfBeforeProjector
import Definitions.hex_3f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapTypingsEquiv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3b.hex_6f.Thm_Formalism_L2_Pj_adel_muPin
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_7b.hex_ca.Thm_GlobalTheory_FieldBC_secBC_and_cuspBC
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_57.hex_3a.Thm_GlobalTheory_LevelEquivCompare_inR
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_68.hex_e4.Thm_GlobalTheory_PhaseRational_adel_muPin_leftInv
import Theorems.hex_68.hex_15.Thm_GlobalTheory_PhaseRational_rdU_of_isBC
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.OneMapRefCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeDeterminantCharacters
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (T : CoreJ D) (i : Fin D.R.m) {c' : Coeff T.Q.l} (hle : T.Q.c.F ≤ c'.F)
  (hV : T.V ((i : ℕ) + 1) (sigB T hle) = Wc D i)
namespace GlobalTheory.OneMapRefCompare
theorem _root_.solution (h : LawsM T.toCore) (a : (D.host.E →+* ℂ) × ℕ → ℕ) {n : ℕ} (hd : Dom a n) (cc : Cmp T i hle → ℂ)
    {f : Rul (T.Q.Xo ((i : ℕ) + 1)) c'} (hf : f ∈ sec (T.Q.Xo ((i : ℕ) + 1)) c' a n) :
    ∀ γ ∈ GQ (Wc D i), ∀ g, adC' T i hle hV a cc f (γ * g) = adC' T i hle hV a cc f g := by
  obtain ⟨m, as, fs, hfs, hBC⟩ := (GlobalTheory.FieldBC.secBC_and_cuspBC _ _ _ _ _ _ _ hle).1 a n f hf
  have e : ∀ g, adC' T i hle hV a cc f g = ∑ k, c'.F.val.toRingHom (as k) * ((lieFac (T.Q.Dw ((i : ℕ) + 1)) (xiR D) a : ℂ) *
      adel (Wc D i) (castDict hV (T.dict _ _)) (muPin (Wc D i) (castDict hV (T.dict _ _)) (castDict hV (T.mu _ _)) cc)
        (rdU (T.U _ _) (fs k)) g) := fun g => by
    refine (congrArg (_ * ·) (GlobalTheory.PhaseRational.rdU_of_isBC hle _ _ hBC _ _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [adel_muPin]
    unfold castDict toDict
    ring
  intro γ hγ g
  rw [e, e]
  exact Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (congrArg (_ * ·)
    (GlobalTheory.PhaseRational.adel_muPin_leftInv h (GlobalTheory.LevelEquivCompare.inR i) (σ := sigB T hle) T.toCore.good_σ₀ hV cc hd (hfs k)
      γ hγ g))
end GlobalTheory.OneMapRefCompare
