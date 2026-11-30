-- Prove2me | solution 1 for GlobalTheory.Triple.exists_blockChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:44:27.111223+00:00
-- url     : https://prove2.me/submissions/9fe7d691-2564-4c70-901a-6ff669cd8b6e

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_9a.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TameGeneratorProjectors
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_c0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarizedGaloisRep
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Theorems.hex_c7.hex_e0.Thm_GlobalTheory_Triple_eExp_int
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_GalChar_AlmostIn_mul
import Theorems.hex_17.hex_15.Thm_GlobalTheory_GalChar_almostIn_of_valuesIn
import Theorems.hex_a5.hex_27.Thm_GlobalTheory_GalChar_block_alg
import Theorems.hex_9f.hex_68.Thm_GlobalTheory_GalChar_del_alg
import Theorems.hex_3f.hex_05.Thm_GlobalTheory_GalChar_exists_isAlgPos_mu0
import Theorems.hex_28.hex_fe.Thm_GlobalTheory_GalChar_exists_isGal
import Theorems.hex_a3.hex_75.Thm_GlobalTheory_GalChar_isAlgPos_mul
import Theorems.hex_22.hex_d9.Thm_GlobalTheory_GalChar_odd_r
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Triple
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.L2.Host (HChar CharFrame embLL0 eExp ValLL0)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
open GlobalTheory.GalChar (IsGal toQ block)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE toFb)
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary (embOver)
variable {D : D7}
variable (C : CharFrame D)
variable {C} {X : NTw D.R D.host D.what₂ D.LL0 D.nd} {i : X.Tw} {b : Bool} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om}
namespace GlobalTheory.Triple
theorem _root_.solution (ha : IsGlobalArtin art) (hC : ValLL0 D C) (ρ : Reading X i b) (j : Fin D.R.m) :
    ∃ (χ : GalE D →* (X.O0 i)ˣ) (n : _), IsGal art ρ.κ ρ.ι (blockChar C (X.l i) j) n χ := by
  obtain ⟨n0, h0⟩ := GlobalTheory.GalChar.exists_isAlgPos_mu0 (hframe C) eExp_int j
  obtain ⟨n, hn⟩ := GlobalTheory.GalChar.block_alg (hframe C)
    ⟨_, GlobalTheory.GalChar.isAlgPos_mul h0 (GlobalTheory.GalChar.del_alg (hframe C) (X.l i))⟩
  have hδ : (C.delAt (X.l i)).ValuesIn 0 (embLL0 D) := by
    unfold CharFrame.delAt
    split_ifs
    exacts [hC.del', hC.del]
  obtain ⟨χ, hχ⟩ := GlobalTheory.GalChar.exists_isGal (X.twistBaseCoefficientRing_isAdic i) ρ.κ_alg ha hn ρ.read
    (((GlobalTheory.GalChar.almostIn_of_valuesIn (hC.mu0 j)).mul (GlobalTheory.GalChar.almostIn_of_valuesIn hδ)).block hC.eta
      (GlobalTheory.GalChar.odd_r D.R))
  exact ⟨χ, n, hχ⟩
end GlobalTheory.Triple
