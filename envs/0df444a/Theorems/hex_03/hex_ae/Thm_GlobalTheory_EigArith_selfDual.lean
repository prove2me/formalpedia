-- Prove2me | Theorems.hex_03.hex_ae.Thm_GlobalTheory_EigArith_selfDual
-- name    : GlobalTheory.EigArith.selfDual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:48:53.374802+00:00
-- url     : https://prove2.me/theorems/03aefd96-ea7d-5b7f-a754-98ac5ec2fcfd
-- title:
--   Eig Arith: self Dual
-- statement:
--   The Eig Arith construction uses the self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean#L309-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean#L309-L380

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrimeStatement
import Definitions.hex_d1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTriangularDecompositionStatement
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorIntegralCompletionStatement
import Definitions.hex_0e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBoundStatement
import Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeLatticeSymplecticBasis
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_95.hex_c4.Thm_GlobalTheory_Member_LatSelfDual_selfDual
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_6e.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOrthogonality_selfDual
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigArith
open Matrix
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {F : Type} [Field F] [CharZero F] {N : ℕ}

theorem GlobalTheory.EigArith.selfDual (φ₀ : E →+* F) (R : Subring F) (bar : 𝓞 E ≃+* 𝓞 E) (Φ : Set (E →+* F))
    (hΦ : ∀ σ τ : E →+* F, (∀ α : 𝓞 E, τ (α : E) = σ ((bar α : 𝓞 E) : E)) → (σ ∈ Φ ↔ τ ∉ Φ))
    (ρ : 𝓞 E →+* Matrix (Fin N) (Fin N) ℤ) (J : Matrix (Fin N) (Fin N) ℤ) (hJ : IsUnit J.det)
    (hρ : ∀ α, (ρ α).transpose * J = J * ρ (bar α)) (A : 𝓞 E →+* Matrix (Fin N) (Fin N) F)
    (hA : ∀ a, A a = (ρ a).map (Int.castRingHom F))
    (r : (E →+* F) → Module.Free.ChooseBasisIndex ℤ (𝓞 E) → F) (hr : ∀ τ k, r τ k ∈ R) (c : (E →+* F) → F)
    (hc : ∀ τ, c τ = ∑ k, r τ k * τ ((integralBasis E).traceDual k))
    (hq : ∀ τ k, ∃ q ∈ R, τ ((integralBasis E).traceDual k) = q * c τ) (hc0 : ∀ τ, c τ ≠ 0)
    (b : Fin N → (E →+* F)) (U L : Matrix (Fin N) (Fin N) F) (hUL : ∀ i j, U i j ∈ R ∧ L i j ∈ R)
    (hU : ∀ s, (prj A (b s)).mulVec (fun i => U i s) = fun i => U i s) (cf : (E →+* F) → F)
    (hcf : ∀ τ, cf τ = if τ ∈ Φ then c τ else 1) (P Q : Matrix (Fin N) (Fin N) F)
    (hP : ∀ s, P s = (cf (b s))⁻¹ • (L s ᵥ* prj A (b s))) (hQ : ∀ i s, Q i s = cf (b s) * U i s) (i j : Fin N) :
    (Qᵀ * J.map (Int.castRingHom F) * Q) i j ∈ R ∧ (P * (J.map (Int.castRingHom F))⁻¹ * Pᵀ) i j ∈ R := by sorry
