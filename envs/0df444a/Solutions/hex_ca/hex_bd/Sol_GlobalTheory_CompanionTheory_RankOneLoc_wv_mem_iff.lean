-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankOneLoc.wv_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:24:40.615542+00:00
-- url     : https://prove2.me/submissions/dcdad0e1-5e47-4358-bfb5-0cc5138cdd13

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_53.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalLatticeCompactOpenUnitVolumeStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_7f.hex_6a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlaces
import Definitions.hex_fd.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesBoundedAlmostAll
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_3b.hex_ed.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilFormulaRange
import Definitions.hex_96.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TmulAlgebraMap
import Definitions.hex_fb.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityOfMassOne
import Theorems.hex_c6.hex_1b.Thm_CompanionTheory_SWFin_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2f.hex_22.Thm_GlobalTheory_CompanionTheory_RankOneLoc_cd_inj
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open PositivityTheory.SiegelWeilFormula.Densx PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankOneLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {J : Matrix (Fin 1) (Fin 1) E} {b2 : Module.Basis (Fin 2) F E} {δ : E} {D j₀ : F}
  {v : HeightOneSpectrum (𝓞 F)}
  {m : HermR (Fv F v) σ 1 → Measure (Fin 1 → Fin 1 → Fv F v ⊗[F] E)}
  {L : Set (Fin 1 → Fin 1 → Fv F v ⊗[F] E)}
namespace GlobalTheory.CompanionTheory.RankOneLoc
theorem _root_.solution (h0 : b2 0 = 1) (h1 : b2 1 = δ) (h2 : Valued.v (2 : Fv F v) = 1) {t : Fv F v}
    (vt : Valued.v t = 1)
    (hL : ∀ X, X ∈ L ↔ ∃ a c : Fv F v, a ∈ v.adicCompletionIntegers F ∧ c ∈ v.adicCompletionIntegers F ∧ X 0 0 = cd F δ a c)
    {X : Fin 1 → Fin 1 → Fv F v ⊗[F] E} {p q : Fv F v} (hX : X 0 0 = wv F δ t p q) :
    X ∈ L ↔ p ∈ v.adicCompletionIntegers F ∧ q ∈ v.adicCompletionIntegers F := by
  have h20 : (2 : Fv F v) ≠ 0 := by
    intro h
    rw [h, map_zero] at h2
    exact zero_ne_one h2
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, map_zero] at vt
    exact zero_ne_one vt
  have htO : t ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact vt.le
  have htiO : t⁻¹ ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, vt, inv_one]
  have h2iO : (2 : Fv F v)⁻¹ ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, h2, inv_one]
  rw [hL]
  constructor
  · rintro ⟨a, c, ha, hc, hac⟩
    rw [hX] at hac
    obtain ⟨e1, e2⟩ := cd_inj h0 h1 hac
    have ep : p = a + c * t := by
      rw [← e1, ← e2]
      field_simp
      ring
    have eq : q = a - c * t := by
      rw [← e1, ← e2]
      field_simp
      ring
    rw [ep, eq]
    exact ⟨add_mem ha (mul_mem hc htO), sub_mem ha (mul_mem hc htO)⟩
  · rintro ⟨hp, hq⟩
    refine ⟨(p + q) / 2, (p - q) / (2 * t), ?_, ?_, hX⟩
    · rw [div_eq_mul_inv]
      exact mul_mem (add_mem hp hq) h2iO
    · rw [div_eq_mul_inv, mul_inv]
      exact mul_mem (sub_mem hp hq) (mul_mem h2iO htiO)
end GlobalTheory.CompanionTheory.RankOneLoc
