-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GoodCoeff.goodO_structure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:52:37.868132+00:00
-- url     : https://prove2.me/submissions/81132043-46d4-4a2e-ba99-7d0004a74dc2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasis
import Theorems.hex_cb.hex_7e.Thm_GlobalTheory_CompanionTheory_GoodCoeff_basis_nhds
import Theorems.hex_cb.hex_30.Thm_GlobalTheory_CompanionTheory_GoodCoeff_isAdicComplete
import Theorems.hex_f1.hex_f9.Thm_GlobalTheory_CompanionTheory_GoodCoeff_finite_quotient
import Theorems.hex_bc.hex_63.Thm_GlobalTheory_CompanionTheory_GoodCoeff_t2_and_compact
import Theorems.hex_ac.hex_c7.Thm_GlobalTheory_CompanionTheory_GoodCoeff_exists_pow_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_98.hex_db.Thm_GlobalTheory_TateTop_exists_ringHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GoodCoeff
variable {l : ℕ} [Fact l.Prime] {LL O : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  [CommRing O] [Algebra O LL]
open GlobalTheory.TateTop
namespace GlobalTheory.CompanionTheory.GoodCoeff
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∀ (LL : Type) [Field LL] [Algebra ℚ_[l] LL]
    [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O →
    ∀ ϖ : O, Irreducible ϖ → IsAdicComplete (Ideal.span {ϖ}) O ∧ Finite (O ⧸ Ideal.span {ϖ}) ∧
      IsCompact (Set.range (algebraMap O LL)) ∧
      (∃ e : ℕ, (l : O) ∈ Ideal.span {ϖ} ∧ ϖ ^ e ∈ Ideal.span {(l : O)}) ∧
      (nhds (0 : LL)).HasBasis (fun _ : ℕ => True)
        (fun n => (fun o : O => algebraMap O LL (ϖ ^ n * o)) '' Set.univ) ∧
      ∀ u : ℤ_[l], algebraMap ℚ_[l] LL (u : ℚ_[l]) ∈ Set.range (algebraMap O LL) := by
  intro l _ LL _ _ _ O _ _ hG ϖ hϖ
  obtain ⟨ht2, hc⟩ := t2_and_compact hG
  have hop := hG.2.2.2.2
  have htr := hG.2.2.2.1
  obtain ⟨ι, hι⟩ := exists_ringHom hG
  have hpow := exists_pow_mem hG hϖ
  obtain ⟨⟨hD, hdvr, hfr⟩, -⟩ := hG
  exact ⟨isAdicComplete (LL := LL) hc hϖ, finite_quotient (LL := LL) hop hc hϖ, hc, hpow,
    basis_nhds hop hc hϖ, fun u => ⟨ι u, hι u⟩⟩
end GlobalTheory.CompanionTheory.GoodCoeff
