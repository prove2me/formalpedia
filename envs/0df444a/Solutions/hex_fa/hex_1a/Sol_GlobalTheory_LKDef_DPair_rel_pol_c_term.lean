-- Prove2me | solution 1 for GlobalTheory.LKDef.DPair.rel_pol_c_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:11:07.573612+00:00
-- url     : https://prove2.me/submissions/55437a2d-2039-4c8c-9332-3e397d088e23

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_7a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTripleTrivializationsDifferByGroupPoint
import Definitions.hex_0a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjOfTwistedNormConjHermitianTripleRegulStatement
import Definitions.hex_bb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapCentralizerRegularTwistedCentraliser
import Definitions.hex_4e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzIsogenyClassPointSumConjData
import Definitions.hex_9f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzIsogenyClassPointSumCompMulEquiv
import Definitions.hex_c2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SigmaSplitSymmInl
import Definitions.hex_10.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsOrbitalTermEq
import Theorems.hex_b6.hex_29.Thm_GlobalTheory_LKDef_DRel_rel_pol_c
import Theorems.hex_9f.hex_a1.Thm_GlobalTheory_LKDef_DRel_term_eq_of_rel
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ee.hex_1d.Thm_GlobalTheory_LKMid_Pair_rel_pol_c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.DPair
namespace GlobalTheory.LKDef.DPair
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (Q Q' : DPair G), Q.Rel Q' → Q.pol = Q'.pol ∧ Q.c = Q'.c ∧ ∀ (Kf : Subgroup G.GAf) (f : G.GAf → ℂ) (r : ℕ) (K : Subgroup (Gr G r)) (φ : Gr G r → ℂ), 0 < r → (∀ k ∈ Kf, ∀ g, f (k⁻¹ * g * k) = f g) → (∀ k ∈ K, ∀ g, φ (k⁻¹ * g * sigG G r k) = φ g) → Q.term Kf f r K φ = Q'.term Kf f r K φ := by
  intro p _ G Q Q' h
  obtain ⟨h1, h2⟩ := GlobalTheory.LKDef.DRel.rel_pol_c Q Q' h
  refine ⟨h1.symm, h2.symm, fun Kf f r K φ hr hf hφ => ?_⟩
  exact (GlobalTheory.LKDef.DRel.term_eq_of_rel G Q Q' Kf f r K φ hr hf hφ h).symm
end GlobalTheory.LKDef.DPair
