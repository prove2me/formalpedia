-- Prove2me | Theorems.hex_03.hex_2b.Thm_Formalism_L2_goodRow_congr
-- name    : Formalism.L2.goodRow_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:55:27.724518+00:00
-- url     : https://prove2.me/theorems/032b41f6-7f30-46e4-816b-a6740b6852c0
-- title:
--   L2: good Row congr
-- statement:
--   The L2 construction uses the good Row congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L207-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L207-L215

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Gal
open Formalism Formalism.L2
open Polynomial

theorem Formalism.L2.goodRow_congr (D : D7) (σ : D.what₂.FT) (χ' : ∀ k, D.nd.PlG k → Fin D.R.m → (ZMod (D.host.g k))ˣ)
    (h : ∀ k v j, χ' k v j = D.nd.chiT k v j ∨ χ' k v j = (D.nd.chiT k v j)⁻¹) :
    D.nd.goodRow σ ↔ ∀ k, haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
      Formalism.CyclotomicNorms.IsGood D.R.r (D.host.g k) (D.nd.lab k σ) (χ' k) ∧
      Formalism.CyclotomicNorms.IsGood D.R.r (D.host.g k) (D.nd.lab k σ) (fun v j => (χ' k v j)⁻¹) := by sorry
