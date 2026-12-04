-- Prove2me | Theorems.hex_21.hex_a0.Thm_GlobalTheory_KerT_exists_cst_one
-- name    : GlobalTheory.KerT.exists_cst_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:53.262771+00:00
-- url     : https://prove2.me/theorems/21a0ef9a-75be-542d-a119-73d7ab1d9ed9
-- title:
--   Ker T: exists cst one
-- statement:
--   The Ker T construction uses the exists cst one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/JetsAllOfColIn.lean#L20-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/JetsAllOfColIn.lean#L20-L53

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonField
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharLocalEqInvTypeCharacter
import Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_fa.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValPowClassNumber
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_JetsAllOfColIn
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory GlobalTheory.KerT

theorem GlobalTheory.KerT.exists_cst_one {Z : Dat} (hZ : Z.Ok) {sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)} (hsel : IsSel Z.X sel)
    (S : Set ℕ) {m0 : Fin Z.R.m → Formalism.L2.Host.HChar Z.X.E} {eta : Formalism.L2.Host.HChar Z.X.E}
    (ht : Z.Ch.Tied Z.sig0 (fun j τ => (Z.W.row τ).e j) m0 eta) (hsq : ∀ k, ∃ r : Z.X.K, r ^ 2 = (Z.Pr.g k : Z.X.K))
    (hω : ∀ k, ∃ ω : Z.X.K, Z.sig0 ω = Complex.exp (2 * Real.pi * Complex.I / (Z.Pr.g k : ℂ))) :
    ∃ cst : LocCst Z.X (rowSG Z.Pr sel (1 : Tup Z.X.F Z.X.E Z.X.K S)),
      cst.Ok ∧ MuqTieG (Pr := Z.Pr) (R := Z.R) sel 1 cst Z.sig0 m0 := by sorry
