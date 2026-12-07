-- Prove2me | Theorems.hex_18.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Fl_LocR_isLocBasis_comb
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.LocR.isLocBasis_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:24:07.092627+00:00
-- url     : https://prove2.me/theorems/18e1ad92-1c2a-5fe8-a557-f32e80f0e6d9
-- title:
--   Loc R: is Loc Basis comb
-- statement:
--   The Loc R construction uses the is Loc Basis comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocalBasisGramDeterminantBound.lean#L281-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocalBasisGramDeterminantBound.lean#L281-L326

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_dd.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SkewHermitianDiagonalizableStatement
import Definitions.hex_db.hex_02.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsRealDifferentGeneratorStatement
import Definitions.hex_cd.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicIntegralIffDenominatorStatement
import Definitions.hex_83.hex_16.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsNotMemSubConjStatement
import Definitions.hex_e5.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramDeterminantLogDifferentStatement
import Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsLocalBasisStatement
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_2c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalBasisGramDeterminantBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.LocR
open NumberField
variable (E : Type) [Field E] [NumberField E]
variable {E}
variable (E)
variable {E}

theorem GlobalTheory.CompanionTheory.Ar.Fl.LocR.isLocBasis_comb {O M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M] {ι : Type} [Fintype ι]
    [DecidableEq ι] {x : ι → M} {ℓ : ℕ} (hℓ : ℓ.Prime) (A B : Matrix ι ι O) (N : ℕ) (hN : ¬ ℓ ∣ N) (hN0 : (N : O) ≠ 0)
    (hBA : B * A = (N : O) • (1 : Matrix ι ι O)) (hx : IsLocBasis O ℓ x) :
    IsLocBasis O ℓ (fun a => ∑ k, A a k • x k) := by sorry
