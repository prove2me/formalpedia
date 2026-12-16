-- Prove2me | solution 1 for GlobalTheory.Proof.LetterConjugation.letters_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:03:54.834479+00:00
-- url     : https://prove2.me/submissions/f2c91eda-90bf-4af5-8cad-6128b5c3c64e

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Theorems.hex_8b.hex_b8.Thm_GlobalTheory_Proof_LetterConjugation_mem_letters
import Theorems.hex_b0.hex_8a.Thm_GlobalTheory_Proof_LetterConjugation_nodup_letters
import Theorems.hex_ee.hex_b1.Thm_GlobalTheory_Proof_LetterConjugation_conj_ne
import Theorems.hex_12.hex_a0.Thm_GlobalTheory_Proof_LetterConjugation_two_mul_length
import Theorems.hex_ab.hex_c3.Thm_GlobalTheory_Proof_LetterConjugation_finrank_host
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq
import Theorems.hex_cf.hex_91.Thm_GlobalTheory_PinNum_finrank_host
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LetterConjugation
namespace GlobalTheory.Proof.LetterConjugation
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ), (letters S.Dw).length = D.R.f * N ∧ (letters S.Dw).Nodup ∧ (∀ x, x ∈ letters S.Dw) ∧ ∀ t : D.what₂.Tau, S.Dw.mult (DV.tauEmb D t) = j ∧ S.Dw.mult (conjEmb (DV.tauEmb D t)) = N - j := by
  intro D A N j S _ _
  refine ⟨?_, nodup_letters _, mem_letters _, fun t => ⟨?_, ?_⟩⟩
  · have h := two_mul_length S.Dw
    rw [finrank_host, S.rank_eq, mul_assoc] at h
    omega
  · rw [Datum.mult, if_pos (A.cm t), S.p_eq]
  · rw [Datum.mult, if_neg (conj_ne (A.cm t))]
    have := S.p_eq
    have := S.rank_eq
    omega
end GlobalTheory.Proof.LetterConjugation
