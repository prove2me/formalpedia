-- Prove2me | Theorems.hex_16.hex_5a.Thm_GlobalTheory_LineConst_projLine_map_const
-- name    : GlobalTheory.LineConst.projLine_map_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:37.476486+00:00
-- url     : https://prove2.me/theorems/165afed4-e143-531d-bd5c-09400d9af5f1
-- title:
--   Line Const: proj Line map const
-- statement:
--   The Line Const construction uses the proj Line map const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveLineToAbelianVarietyConst.lean#L19-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveLineToAbelianVarietyConst.lean#L19-L118

import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_b4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaleInvOfFamMap
import Definitions.hex_c1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenSetOfChartsMemStatement
import Definitions.hex_41.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartMapIntoAffineConstStatement
import Definitions.hex_35.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreLineOverSurjectionStatement
import Definitions.hex_d1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineLineMorphismConstantOfConstOnNonzeroStatement
import Definitions.hex_e8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PuncturedLineOpenCofiniteStatement
import Definitions.hex_fd.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLineChartFamiliesAgreeOnOverlapStatement
import Definitions.hex_1a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLineToAbelianVarietyConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LineConst
open Polynomial

theorem GlobalTheory.LineConst.projLine_map_const : ∀ (k : Type) [Field k] [IsAlgClosed k] (B : Over (Sp k)) [GrpObj B], IsAbelianScheme B → ∀ (f₀ f₁ : Sp (Polynomial k) ⟶ B.left), f₀ ≫ B.hom = spMap (algebraMap k (Polynomial k)) → f₁ ≫ B.hom = spMap (algebraMap k (Polynomial k)) → spMap (algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k))) ≫ f₀ = spMap (Polynomial.aeval (IsLocalization.Away.invSelf (Polynomial.X : Polynomial k) : Localization.Away (Polynomial.X : Polynomial k))).toRingHom ≫ f₁ → ∀ a b : Polynomial k →ₐ[k] k, spMap a.toRingHom ≫ f₀ = spMap b.toRingHom ≫ f₀ := by sorry
