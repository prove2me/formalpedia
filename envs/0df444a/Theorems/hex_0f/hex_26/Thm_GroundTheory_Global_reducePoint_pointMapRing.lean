-- Prove2me | Theorems.hex_0f.hex_26.Thm_GroundTheory_Global_reducePoint_pointMapRing
-- name    : GroundTheory.Global.reducePoint_pointMapRing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:23:05.599656+00:00
-- url     : https://prove2.me/theorems/0f26b30d-a0ee-4f45-8a32-7960c22ee733
-- title:
--   Global: reduce Point point Map Ring
-- statement:
--   The Global construction uses the reduce Point point Map Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionMap.lean#L62-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionMap.lean#L62-L89

import Mathlib
import Definitions.hex_63.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionPoints
import Definitions.hex_b6.hex_19.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionGauss
import Definitions.hex_2f.hex_b6.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_ReductionTorsion
import Definitions.hex_14.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian WeierstrassCurve.Affine
variable {𝒪₁ 𝒪₂ : Type*} [CommRing 𝒪₁] [IsDomain 𝒪₁] [IsDiscreteValuationRing 𝒪₁]
  [CommRing 𝒪₂] [IsDomain 𝒪₂] [IsDiscreteValuationRing 𝒪₂]
  (K₁ K₂ : Type*) [Field K₁] [Field K₂] [Algebra 𝒪₁ K₁] [IsFractionRing 𝒪₁ K₁] [Algebra 𝒪₂ K₂]
  [IsFractionRing 𝒪₂ K₂] {f : 𝒪₁ →+* 𝒪₂} [IsLocalHom f] {σ : K₁ →+* K₂}
  (hσ : σ.comp (algebraMap 𝒪₁ K₁) = (algebraMap 𝒪₂ K₂).comp f) (W : WeierstrassCurve 𝒪₁)
variable [W.IsElliptic] [DecidableEq K₁] [DecidableEq K₂] [DecidableEq (ResidueField 𝒪₁)]
  [DecidableEq (ResidueField 𝒪₂)]

theorem GroundTheory.Global.reducePoint_pointMapRing (P : (curveK K₁ W).Point) :
    reducePoint K₂ (W.map f) (pointCongr (map_curveK_eq K₁ K₂ hσ W)
        (pointMapRing σ (W.map (algebraMap 𝒪₁ K₁)) P)) =
      pointCongr (map_curveRed_eq W)
        (pointMapRing (ResidueField.map f) (W.map (residue 𝒪₁)) (reducePoint K₁ W P)) := by sorry
