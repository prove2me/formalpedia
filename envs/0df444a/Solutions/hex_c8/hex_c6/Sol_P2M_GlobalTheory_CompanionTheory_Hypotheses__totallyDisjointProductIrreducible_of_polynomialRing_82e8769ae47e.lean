-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__totallyDisjointProductIrreducible_of_polynomialRing_82e8769ae47e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T08:34:49.660838+00:00
-- url     : https://prove2.me/submissions/02dcc778-6235-4809-b92d-c3a6197f9a25

import Mathlib
import Definitions.hex_86.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfJhMultEqOne
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_69.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfClsGLEqSingle
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_1c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZelevinskyGrothendieckPolynomialRingOfSegments
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_9d.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TotallyDisjointProductIrreducibleOfPolynomialRin
import Theorems.hex_40.hex_ff.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TDZ_isIrreducible_prod__6927d91d3977
import Theorems.hex_d9.hex_9c.Thm_GlobalTheory_LocGL_hasSupport_of_isCuspSupport
import Theorems.hex_6f.hex_79.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_exists_equiv_of_eq_nu_0defd3297b3a
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Hypotheses₂
theorem _root_.solution :
    GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.BernsteinZelevinskyFiniteness →
      GlobalTheory.Published.ZelevinskyPolynomialRing → GlobalTheory.Published.TotallyDisjointProductIrreducible := by
  intro hG hBZ hZ k _ _ _ _ r t s s' π₁ π₂ d d' σ σ' h₁ h₂ hdis
  refine GlobalTheory.CompanionTheory.Hypotheses₂.TDZ.isIrreducible_prod₂ hG hBZ hZ π₁ π₂ (GlobalTheory.LocGL.hasSupport_of_isCuspSupport h₁)
    (GlobalTheory.LocGL.hasSupport_of_isCuspSupport h₂) ?_
  intro x hx y hy j hj heq
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨hpq, hn⟩ := GlobalTheory.CompanionTheory.Hypotheses₂.TD.exists_equiv_of_eq_nu (σ a) (σ' b) j heq
  exact hdis a b hpq j hj hn
end GlobalTheory.CompanionTheory.Hypotheses₂
