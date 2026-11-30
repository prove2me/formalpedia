-- Prove2me | Theorems.hex_19.hex_c6.Thm_Formalism_RepresentationBoundsCohomology_N1_mcomps_sum
-- name    : Formalism.RepresentationBoundsCohomology.N1.mcomps_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:33:58.483209+00:00
-- url     : https://prove2.me/theorems/19c6a18f-a1de-51af-a3eb-407f272becc5
-- title:
--   N1: mcomps sum
-- statement:
--   The N1 construction uses the mcomps sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/LemmaThreeTameExponent.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/LemmaThreeTameExponent.lean#L95-L97

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset
variable {ℓ : ℕ} {A : Type} [CommRing A] (φA : A →+* A) (ε : A)
  {D' D : Type} [AddCommGroup D'] [Module A D'] [AddCommGroup D] [Module A D] (Φ : D' →+ D)
  (N'' : Submodule A D')
variable (hΦ : ∀ (a : A) (x : D'), Φ (a • x) = φA a • Φ x)
include hΦ

theorem Formalism.RepresentationBoundsCohomology.N1.mcomps_sum {κ : Type} (s : Finset κ) (f : κ → D) (h : ∀ i ∈ s, MComps ε Φ N'' ℓ (f i)) :
    MComps ε Φ N'' ℓ (∑ i ∈ s, f i) := by sorry
