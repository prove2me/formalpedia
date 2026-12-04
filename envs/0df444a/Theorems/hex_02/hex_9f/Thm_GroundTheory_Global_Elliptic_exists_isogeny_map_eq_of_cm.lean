-- Prove2me | Theorems.hex_02.hex_9f.Thm_GroundTheory_Global_Elliptic_exists_isogeny_map_eq_of_cm
-- name    : GroundTheory.Global.Elliptic.exists_isogeny_map_eq_of_cm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:03:23.046718+00:00
-- url     : https://prove2.me/theorems/029f63c0-5136-5ccf-a1d0-c3ecf1e29875
-- title:
--   Elliptic: exists isogeny map eq of cm
-- statement:
--   The Elliptic construction uses the exists isogeny map eq of cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityDescent.lean#L112-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityDescent.lean#L112-L134

import Mathlib
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField Polynomial
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
include hK

theorem GroundTheory.Global.Elliptic.exists_isogeny_map_eq_of_cm (L : IntermediateField K ℂ) (W : WeierstrassCurve L)
    [W.IsElliptic] (hW : Nonempty (isogEnd (W.baseChange ℂ) ≃+* 𝓞 K))
    (ψ : Isogeny (W.baseChange ℂ) (W.baseChange ℂ)) :
    ∃ φ : Isogeny W W, φ.map (algebraMap L ℂ) = ψ := by sorry
