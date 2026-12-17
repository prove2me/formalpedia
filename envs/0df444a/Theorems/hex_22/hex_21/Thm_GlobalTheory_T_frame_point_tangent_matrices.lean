-- Prove2me | Theorems.hex_22.hex_21.Thm_GlobalTheory_T_frame_point_tangent_matrices
-- name    : GlobalTheory.T.frame_point_tangent_matrices
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:45:40.340172+00:00
-- url     : https://prove2.me/theorems/222199ae-4baa-5939-b7ee-65bdeb5bc5e6
-- title:
--   T: frame point tangent matrices
-- statement:
--   The T construction uses the frame point tangent matrices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FramePointTangentMatricesStatement.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FramePointTangentMatricesStatement.lean#L21-L30

import Mathlib
import Definitions.hex_3e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramePointTangentMatrices
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_d6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecValAt
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointPullbackComparison
import Definitions.hex_f5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramePointTangentMatricesStatement
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frame_point_tangent_matrices : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H)
    (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (L : Type) [CommRing L] [Algebra c.F L] (z₀ : FrPt Xo c L)
    (τ : Psi H) (g₁ : Matrix (Fin (Dw.mult τ.1)) (Fin (Dw.mult τ.1)) L)
    (g₂ : Matrix (Fin (Dw.mult (conjEmb τ.1))) (Fin (Dw.mult (conjEmb τ.1))) L)
    (v₁ : Fin (Dw.mult τ.1) → (Sp (DualNumber L) ⟶ Xo.univ.t.G.left))
    (v₂ : Fin (Dw.mult (conjEmb τ.1)) → (Sp (DualNumber L) ⟶ Xo.univ.t.G.left)),
    IsUnit g₁.det → IsUnit g₂.det → (∀ i, IsCombAt z₀.x (z₀.u τ.1) (g₁ i) (v₁ i)) →
    (∀ i, IsCombAt z₀.x (z₀.u (conjEmb τ.1)) (g₂ i) (v₂ i)) →
    ∃ z : FrPt Xo c L, z.x = z₀.x ∧ (∀ i, z.u τ.1 i = v₁ i) ∧ ∀ i, z.u (conjEmb τ.1) i = v₂ i := by sorry
