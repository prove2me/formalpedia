-- Prove2me | Theorems.hex_21.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Fl_exists_cmPoint_locBasis_frames
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.exists_cmPoint_locBasis_frames
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:34:41.751592+00:00
-- url     : https://prove2.me/theorems/211712f1-1b7d-5502-baa7-f8a639f23d39
-- title:
--   Fl: exists cm Point loc Basis frames
-- statement:
--   The Fl construction uses the exists cm Point loc Basis frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsCmPeriodEmbedding.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsCmPeriodEmbedding.lean#L16-L28

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_41.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PureFamilyDecompositionStatement
import Definitions.hex_92.hex_73.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PurePeriodLocalBasisExistsStatement
import Definitions.hex_e2.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrameStatement
import Definitions.hex_27.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPeriodAlgebraicStatement
import Definitions.hex_5c.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCmPeriodEmbedding
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl

theorem GlobalTheory.CompanionTheory.Ar.Fl.exists_cmPoint_locBasis_frames :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n) (Z : ∀ b : Bool, Curve0 H (sgnRt H b)) (τ : E →+* ℂ) (ℓ : Nat.Primes) (k : IntermediateField ℚ ℂ), FiniteDimensional ℚ k → IsTypeFn H D.p D.q ty → τ (H.rt : E) = H.rt0 → ∃ (P : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty P) (x : Fin D.p ⊕ Fin D.q → (FU.Di i).La) (hx : IsPure hP x) (X : CMPack Z c FU i hP) (v : Vecs X.y D.p) (w : Vecs X.y D.q), k ≤ X.K ∧ IsLocBasis (𝓞 E) ℓ x ∧ X.IsCMFrame τ hx v w := by sorry
