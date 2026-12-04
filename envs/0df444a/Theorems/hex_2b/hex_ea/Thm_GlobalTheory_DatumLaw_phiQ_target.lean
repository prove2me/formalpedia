-- Prove2me | Theorems.hex_2b.hex_ea.Thm_GlobalTheory_DatumLaw_phiQ_target
-- name    : GlobalTheory.DatumLaw.phiQ_target
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:45:06.119931+00:00
-- url     : https://prove2.me/theorems/2beaabb6-3e2d-55c8-a804-20f86f5e1a40
-- title:
--   Datum Law: phi Q target
-- statement:
--   The Datum Law construction uses the phi Q target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L775-L794
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L775-L794

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
  {k₀ k₁ rS r t i c' n' c n : ℕ}

theorem GlobalTheory.DatumLaw.phiQ_target {kj : ℕ} (hk : k₀ ≤ kj) (hn : kj ≤ n) (hr : r = kj + c) (ha : r ≤ n' + c')
    {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hg : g ∈ JQ P (qOf P) kj n c) (x : HomE E (n' + c') (n + c)) :
    PhiQ (qOf P) ξ k₀ r c' n' c n (g.toLinearMap ∘ₗ x) * unitV ξ⁻¹ ((LinearEquiv.det g : Eˣ) : E) =
      lamQB ξ kj n g.toLinearMap * PhiQ (qOf P) ξ k₀ r c' n' c n x := by sorry
