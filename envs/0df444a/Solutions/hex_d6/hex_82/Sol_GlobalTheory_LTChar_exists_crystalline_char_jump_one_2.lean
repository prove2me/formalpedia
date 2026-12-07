-- Prove2me | solution 2 for GlobalTheory.LTChar.exists_crystalline_char_jump_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:10.01007+00:00
-- url     : https://prove2.me/submissions/69e36157-ebcd-40b2-8921-75dc13406f29

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_c5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicPeriodLocalPrimeStatement
import Definitions.hex_ed.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisPeriodRatioMemUnramifiedStatement
import Definitions.hex_cc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedCharacterOfEigenUnitStatement
import Definitions.hex_b2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGaloisCharacterOfBcrisUnitFilOneStatement
import Definitions.hex_d6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousIntegralUnitCharOfCharStatement
import Definitions.hex_90.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharacterJumpOneAtEmbeddingStatement
import Definitions.hex_78.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallineCharJumpOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_28.hex_66.Thm_GlobalTheory_T_continuous_galois_character_of_bcris_unit_fil_one
import Theorems.hex_b1.hex_9a.Thm_GlobalTheory_T_crystalline_character_jump_one_at_embedding
import Theorems.hex_9f.hex_ed.Thm_GlobalTheory_T_exists_continuous_integralUnitChar_of_char
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_T_exists_cyclotomic_period_local_prime
import Theorems.hex_99.hex_af.Thm_GlobalTheory_T_exists_unramified_character_of_eigen_unit
import Theorems.hex_8f.hex_ab.Thm_GlobalTheory_T_galois_periodRatio_mem_unramified_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open Classical
open GlobalTheory GlobalTheory.LTChar
namespace GlobalTheory.LTChar
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K LL : FinExt l), CaseA K LL → ∀ τ₀ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1, ∃ χ : ↥(GK K) →* (↥(OL LL))ˣ, Continuous (fun g => (((χ g : (↥(OL LL))ˣ) : ↥(OL LL)) : ↥LL.1)) ∧ IsCrys (P.PD K) (charRep ((Units.map (algebraMap ↥(OL LL) ↥LL.1).toMonoidHom).comp χ)) ∧ ∀ τ b, multV (P.PD K) (charRep ((Units.map (algebraMap ↥(OL LL) ↥LL.1).toMonoidHom).comp χ)) τ b = if b = (if τ = τ₀ then 1 else 0) then 1 else 0 := by
  intro l _ P AI hT K LL hA τ₀
  haveI := (P.PD K).finK₀
  have hn : 0 < finrank ℚ_[l] ↥(K0 K) := Module.finrank_pos
  obtain ⟨x, hxu, hxφ, hx1, hx2, hxj⟩ := GlobalTheory.T.exists_cyclotomic_period_local_prime l P AI hT K _ hn
  obtain ⟨c, hc⟩ := GlobalTheory.T.exists_unramified_character_of_eigen_unit l P K x hxu (GlobalTheory.T.galois_periodRatio_mem_unramified_alt l P AI hT K x hxu hxφ hx1 hx2 hxj)
  have hcont := GlobalTheory.T.continuous_galois_character_of_bcris_unit_fil_one l P AI hT K x hxu hx1 hx2 c hc
  obtain ⟨χ, hχc, hχ⟩ := GlobalTheory.T.exists_continuous_integralUnitChar_of_char l K LL τ₀ c hcont
  exact ⟨χ, hχc, GlobalTheory.T.crystalline_character_jump_one_at_embedding l P AI hT K LL hA τ₀ x hxu hxφ hx1 hx2 hxj c hc _ hχc hχ⟩
end GlobalTheory.LTChar
