-- Prove2me | solution 1 for GlobalTheory.HalfCsd.exists_unitary_csd_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:22:41.139484+00:00
-- url     : https://prove2.me/submissions/1f02ce6b-96d0-4fbe-9c74-f7c9f8401e5a

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_dc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterRestriction
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterOfIdeleClass
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_23.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateSymplecticCharacterExists
import Theorems.hex_6a.hex_d9.Thm_GlobalTheory_HalfCsd_eta_infDiag
import Theorems.hex_3a.hex_7d.Thm_GlobalTheory_HalfCsd_exists_hchar_norm
import Theorems.hex_86.hex_c2.Thm_GlobalTheory_HalfCsd_isCsd_of_norms
import Theorems.hex_16.hex_e0.Thm_GlobalTheory_HalfCsd_expo_half
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_6e.hex_a2.Thm_GlobalTheory_IdeleNormChar_globalNormIndexTwo
import Theorems.hex_16.hex_d1.Thm_GlobalTheory_QNorm_IsQuad_finrank_eq_two
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.HalfCsd
open Formalism.L2.Host (HChar infDiag upF etaInf)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.HalfCsd
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], ∃ η : Formalism.L2.Host.HChar E,
    η.IsUnitary ∧ (CG.ofChar η).IsCsd ∧ ∀ τ : E →+* ℂ, ∃ k : ℤ, expo η τ = (k : ℂ) + 1 / 2 := by
  intro E _ _ _
  have hcm : IsCMExt (maximalRealSubfield E) E (IsCMField.complexConj E).toAlgHom :=
    ⟨inferInstance, inferInstance, Algebra.IsQuadraticExtension.finrank_eq_two _ _,
      fun τ x => IsCMField.complexEmbedding_complexConj E τ x⟩
  obtain ⟨η, hη, -⟩ := GlobalTheory.IdeleNormChar.globalNormIndexTwo (maximalRealSubfield E) E hcm.2.2.1
  have hη' : IsEta (maximalRealSubfield E) E η := hη
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_hchar_norm hcm (IsCMField.complexConj E).toRingEquiv (fun _ => rfl) hη'
  have h5 := isCsd_of_norms H h2 h3
  exact ⟨H, h1, h5, expo_half H h5 fun a => (h4 a).trans (eta_infDiag hcm hη' a)⟩
end GlobalTheory.HalfCsd
