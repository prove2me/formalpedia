-- Prove2me | Theorems.hex_08.hex_ec.Thm_GroundTheory_Global_nsmul_ne_zero_of_notMem_range
-- name    : GroundTheory.Global.nsmul_ne_zero_of_notMem_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:00:41.859574+00:00
-- url     : https://prove2.me/theorems/08ec9c86-e20d-5bc5-9c8e-7182d60f8eda
-- title:
--   Global: nsmul ne zero of not Mem range
-- statement:
--   The Global construction uses the nsmul ne zero of not Mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L45-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L45-L110

import Mathlib
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
import Definitions.hex_a4.hex_66.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SingularCubic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [(W.map (algebraMap 𝒪 K)).IsElliptic] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]
local notation "ι" => algebraMap 𝒪 K
local notation "ρ" => residue 𝒪

theorem GroundTheory.Global.nsmul_ne_zero_of_notMem_range {n : ℕ} (hn : (n : ResidueField 𝒪) ≠ 0) {X Y : K}
    (h : (curveK K W).Nonsingular X Y) (hX : X ∉ Set.range ι) :
    n • WeierstrassCurve.Affine.Point.some _ _ h ≠ 0 := by sorry
