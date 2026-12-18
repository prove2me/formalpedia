-- Prove2me | solution 1 for GlobalTheory.ShFam.KitCheck.exists_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:17:17.408308+00:00
-- url     : https://prove2.me/submissions/57acf659-3467-48ef-8004-b28e60f167e4

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsKitWithKitWith
import Definitions.hex_12.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SSupCompSecId
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_79.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagNonempty
import Definitions.hex_9f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyToroidalBoundaryDataOfSncStatement
import Definitions.hex_31.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundaryOfTorusDataStatement
import Definitions.hex_e3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAt
import Definitions.hex_90.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemNonunitsOfInduces
import Definitions.hex_74.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBettiOfFlatStatement
import Definitions.hex_e4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlatStatement
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_93.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotMemPlaceholder
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_70.hex_34.Thm_GlobalTheory_LocM_exists_at
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_62.hex_b9.Thm_GlobalTheory_ShFam_KitEx_flag_nonempty
import Theorems.hex_fd.hex_b3.Thm_GlobalTheory_ShFam_KitEx_key_nonempty
import Theorems.hex_ad.hex_92.Thm_GlobalTheory_ShFam_Pad_placeW_over
import Theorems.hex_17.hex_58.Thm_GlobalTheory_ShFam_isKitWith_kitWith
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_81.hex_2d.Thm_GlobalTheory_T_exists_boundary_of_torus_data
import Theorems.hex_39.hex_ce.Thm_GlobalTheory_T_nonempty_toroidal_boundary_data_of_snc
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.KitCheck
variable {D : D7}
namespace GlobalTheory.ShFam.KitCheck
theorem _root_.solution (st : StFams D) {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ) (L : CmList A)
    {jC : JC D} (hj : jC.Pinned) (hA : AdmEx S κ) (hP : ∀ (Φ : s.Flag) (x : ToroidalCompactificationData s), Nonempty (PolOf x Φ)) :
    ∃ k d, IsKitOf st A N j S κ s L jC k d := by
  obtain ⟨Φ⟩ := KitEx.flag_nonempty s
  obtain ⟨key⟩ := KitEx.key_nonempty s
  obtain ⟨x⟩ : Nonempty (ToroidalCompactificationData s) := GlobalTheory.T.nonempty_toroidal_boundary_data_of_snc _ _ _ _ _ _ _ _ s.T.Z s.T.snc
  obtain ⟨P⟩ := hP Φ x
  obtain ⟨B, hB⟩ := GlobalTheory.T.exists_boundary_of_torus_data D A N j S κ s L x
  choose cts hc using fun (p : ℕ) [hp : Fact p.Prime] (v : PlL D p) =>
    exists_at D A N j S κ p hp.out _ (placeW_over D p v _ (hj p v)).1
  exact ⟨kitWith _ L Φ key x B P cts hj hA, _, x, P, cts, hj, hA, isKitWith_kitWith _ Φ key hB P hc hj hA⟩
end GlobalTheory.ShFam.KitCheck
