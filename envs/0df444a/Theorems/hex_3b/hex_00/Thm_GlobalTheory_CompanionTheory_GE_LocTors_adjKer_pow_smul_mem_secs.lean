-- Prove2me | Theorems.hex_3b.hex_00.Thm_GlobalTheory_CompanionTheory_GE_LocTors_adjKer_pow_smul_mem_secs
-- name    : GlobalTheory.CompanionTheory.GE.LocTors.adjKer_pow_smul_mem_secs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T18:52:58.069814+00:00
-- url     : https://prove2.me/theorems/3b00db60-2899-5cc9-a847-e314cc115234
-- title:
--   Loc Tors: adj Ker pow smul mem secs
-- statement:
--   The Loc Tors construction uses the adj Ker pow smul mem secs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperBirationalClosedSystem.lean#L53-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperBirationalClosedSystem.lean#L53-L126

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_4d.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardSystemAffineSectionsStatement
import Definitions.hex_8f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacobsonIdealFaithfulModuleStatement
import Definitions.hex_35.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompleteModuleNoetherianRealizationStatement
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSectionsStatement
import Definitions.hex_ff.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSectionsStatement
import Definitions.hex_67.hex_95.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RestrictIso
import Definitions.hex_c6.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperBirationalClosedSystem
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.LocTors

theorem GlobalTheory.CompanionTheory.GE.LocTors.adjKer_pow_smul_mem_secs {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsLocallyNoetherian X] (J : X.IdealSheafData)
    {Z : Scheme.{0}} [Z.Over (Spec (.of A))] (ψ : Z ⟶ J.subscheme) (hψ : IsProper ψ)
    (hover : (ψ ≫ J.subschemeι) ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A)))
    (W : J.subscheme.Opens) (hW : IsIso (ψ ∣_ W)) {E : X.Modules} (hE : IsCoherent E)
    {S : ℕ → Subobject E} (hS : ClosedSys I E S) (hK : ∀ e, Killed J (S e))
    (B : Subobject ((Scheme.Modules.pullback (ψ ≫ J.subschemeι)).obj E))
    (hB : ∀ e, B ⊔ powSub I _ (e + 1) = pullSys I (ψ ≫ J.subschemeι) E S e)
    (V : X.affineOpens) (f : Γ(X, V)) (hf : J.subschemeι ⁻¹ᵁ X.basicOpen f ≤ W)
    (x : Γ(E, V)) (hx : x ∈ secs (adjKer (ψ ≫ J.subschemeι) B) V) :
    ∃ k : ℕ, ∀ n, f ^ k • x ∈ secs (S n) V := by sorry
