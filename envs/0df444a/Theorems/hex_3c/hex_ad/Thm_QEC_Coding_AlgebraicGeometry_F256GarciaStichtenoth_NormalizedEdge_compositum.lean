-- Prove2me | Theorems.hex_3c.hex_ad.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_NormalizedEdge_compositum
-- name    : QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.NormalizedEdge.compositum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T19:10:22.673198+00:00
-- url     : https://prove2.me/theorems/3cad9781-85ef-49cc-89cc-ebdb8795cf3c
-- title:
--   Normalized Edge: compositum
-- statement:
--   Both upper edges of the source's quadratic square are normalized at
--   the contractions of the same supplied final prime.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/NormalizedCompositumEdges.lean#L140-L148
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/NormalizedCompositumEdges.lean#L140-L148

import Definitions.hex_2d.hex_17.Def_QEC_Coding_AlgebraicGeometry_Towers_IntermediateIntegralModels
import Definitions.hex_33.hex_86.Def_QEC_Coding_AlgebraicGeometry_Towers_QuadraticCompositumCell
import Definitions.hex_df.hex_7f.Def_QEC_Coding_AlgebraicGeometry_Differents_RelativeTower
import Definitions.hex_b3.hex_3d.Def_QEC_Coding_AlgebraicGeometry_Towers_NormalizedCompositumEdges
set_option autoImplicit false
open IntermediateField
open scoped QEC.Coding.AlgebraicGeometry.IntermediateIntegralModels
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
attribute [local instance 2500] Algebra.toSMul Algebra.toModule
variable (A F E : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [_root_.Field F] [_root_.Field E] [Algebra A F] [IsFractionRing A F]
    [Algebra F E] [Algebra A E] [IsScalarTower A F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [Algebra F256 F] [Algebra F256 E] [IsScalarTower F256 F E]
    [Module.Finite A (integralClosure A E)]
    (Q : IsDedekindDomain.HeightOneSpectrum (integralClosure A E))
local notation "C" => IntermediateIntegralModels.Model A F E
local notation "P" => IntermediateIntegralModels.prime A F E Q

theorem QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.NormalizedEdge.compositum
    [Finite (IsLocalRing.ResidueField A)]
    {K L M : IntermediateField F E}
    (hLeft : NormalizedEdge A F E Q K L)
    (hRight : NormalizedEdge A F E Q K M) :
    NormalizedEdge A F E Q L (L ⊔ M) ∧
      NormalizedEdge A F E Q M (L ⊔ M) := by sorry
