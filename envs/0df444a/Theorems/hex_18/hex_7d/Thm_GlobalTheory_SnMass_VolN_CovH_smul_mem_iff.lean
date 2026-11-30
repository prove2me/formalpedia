-- Prove2me | Theorems.hex_18.hex_7d.Thm_GlobalTheory_SnMass_VolN_CovH_smul_mem_iff
-- name    : GlobalTheory.SnMass.VolN.CovH.smul_mem_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:01:44.538859+00:00
-- url     : https://prove2.me/theorems/187dafbb-4e46-5828-8762-586633a0f5d1
-- title:
--   Cov H: smul mem iff
-- statement:
--   The Cov H construction uses the smul mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L207-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L207-L231

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLattice
import Definitions.hex_4c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeMiddleLatticeHomLatticeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.CovH
open GlobalTheory.HomCovolume GlobalTheory.SnMass.FrameDual GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
variable {E : Type} [Field E] [NumberField E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.SnMass.VolN.CovH.smul_mem_iff (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (J j i) = J i j)
    {Λ : Submodule (𝓞 E) (Fin n → E)} (hSD : GlobalTheory.SgGlob.SelfDual σ J Λ) {r : ℕ} (e g : Fin r → Fin n → E)
    (hee : ∀ c d, form σ J (e c) (e d) = 0) (hgg : ∀ c d, form σ J (g c) (g d) = 0)
    (hge : ∀ c d, form σ J (g c) (e d) = if c = d then 1 else 0)
    (heg : ∀ c d, form σ J (e c) (g d) = if c = d then 1 else 0)
    (𝔞 : Fin r → FractionalIdeal (𝓞 E)⁰ E) (h0 : ∀ c, 𝔞 c ≠ 0) (hs : ∀ c, Stab σ (𝔞 c))
    (he : ∀ c, ∀ x ∈ 𝔞 c, x • e c ∈ Λ) (hg : ∀ c, ∀ x ∈ (𝔞 c)⁻¹, x • g c ∈ Λ)
    {I : FractionalIdeal (𝓞 E)⁰ E} (hI : I ≠ 0) (hIs : Stab σ I) {t : Fin n → E}
    (ht : ∀ b, form σ J t (e b) = 0 ∧ form σ J t (g b) = 0) :
    (∀ c ∈ I⁻¹, c • t ∈ Λ) ↔
      ∀ x ∈ Λ, (∀ b, form σ J x (e b) = 0 ∧ form σ J x (g b) = 0) → form σ J x t ∈ I := by sorry
