-- Prove2me | Theorems.hex_3d.hex_f2.Thm_GlobalTheory_LocalIsomAt_exists_unitary_mapsTo
-- name    : GlobalTheory.LocalIsomAt.exists_unitary_mapsTo
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:09:06.18763+00:00
-- url     : https://prove2.me/theorems/3df2dcc0-4bde-5c4c-b949-8555375995b0
-- title:
--   Local Isom At: exists unitary maps To
-- statement:
--   The Local Isom At construction uses the exists unitary maps To property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsCoprimeScaledIsometrySameSignature.lean#L156-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsCoprimeScaledIsometrySameSignature.lean#L156-L198

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_3b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsScaledIsometry
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimes
import Definitions.hex_ba.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignature
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open NumberField IsDedekindDomain
open scoped Matrix
open GlobalTheory GlobalTheory.LocalIsomAt
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.LocalIsomAt.exists_unitary_mapsTo {G : Matrix (Fin n) (Fin n) E} (hG : ∀ a b, cc (G a b) = G b a) (hd : G.det ≠ 0)
    {L L' : Submodule (𝓞 E) (Fin n → E)} (hL' : ReciprocityTheory.MultiplicativeHeights.IsLattice L') {b : ℕ} (hb0 : 0 < b)
    (hloc : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), ∃ γ, IsLocalIsometry v G L' G L γ) :
    ∃ γ : Matrix (Fin n) (Fin n) E, γᵀ * G * γ.map cc = G ∧ ∀ x ∈ L,
      ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), (b : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal →
        ∃ s ∉ v.asIdeal, algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) s • (γ *ᵥ x) ∈ L' := by sorry
