-- Prove2me | Theorems.hex_1c.hex_41.Thm_P2M_ChowFormHeightComparison__CF_M_mem_relComps_map_4515c9fd90ae
-- name    : P2M_ChowFormHeightComparison__CF_M_mem_relComps_map_4515c9fd90ae
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:24:25.43643+00:00
-- url     : https://prove2.me/theorems/1c41981e-7067-4de8-ab43-48d6a2067357
-- title:
--   P2 M Chow Form Height Comparison  CF M mem rel Comps map 4515c9fd90ae: P2 M Chow Form Height Comparison  CF M mem rel Comps map 4515c9fd90ae
-- statement:
--   The P2 M Chow Form Height Comparison  CF M mem rel Comps map 4515c9fd90ae construction uses the P2 M Chow Form Height Comparison  CF M mem rel Comps map 4515c9fd90ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsProjPrimeOfRelComps.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsProjPrimeOfRelComps.lean#L79-L82

import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_11.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LowerBoundConditional
import Definitions.hex_e5.hex_26.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsProjPrimeOfRelComps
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
open MvPolynomial NumberField IsDedekindDomain
open GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.M
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "φ" => (MvPolynomial.map (algebraMap (𝓞 K) K) : MvPolynomial (Fin m) (𝓞 K) →+* MvPolynomial (Fin m) K)
local notation "CC" => (C : 𝓞 K →+* MvPolynomial (Fin m) (𝓞 K))

theorem P2M_ChowFormHeightComparison__CF_M_mem_relComps_map_4515c9fd90ae {J : Ideal (MvPolynomial (Fin m) (𝓞 K))} {W : Ideal (MvPolynomial (Fin m) K)} :
    W ∈ relComps (J.map φ) ↔ W.comap φ ∈ relComps J := by sorry

alias «ChowFormHeightComparison₂».«CF».«M».«mem_relComps_map» := P2M_ChowFormHeightComparison__CF_M_mem_relComps_map_4515c9fd90ae
