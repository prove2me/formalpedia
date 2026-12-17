-- Prove2me | Theorems.hex_13.hex_e8.Thm_GlobalTheory_DetHT_ptAt_of_isHTFrame
-- name    : GlobalTheory.DetHT.ptAt_of_isHTFrame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:00:41.332914+00:00
-- url     : https://prove2.me/theorems/13e8b7ef-6662-589e-8c47-55a5300c2464
-- title:
--   Det HT: pt At of is HTFrame
-- statement:
--   The Det HT construction uses the pt At of is HTFrame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameStatement.lean#L156-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameStatement.lean#L156-L249

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_d5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistenceOfComparison
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonStatementHolds
import Definitions.hex_c9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHTFrameCpAndNonempty
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModuliPointIntegralFrameAfterFiniteExtension
import Definitions.hex_96.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniformisedChartAfterValuationRingExt
import Definitions.hex_50.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonExtension
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open scoped NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.FlatModel GlobalTheory.Toroidal
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.VertForm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.DetHT

theorem GlobalTheory.DetHT.ptAt_of_isHTFrame {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
    (Y : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (ν : SABMap Y.oF.t Xo.univ.t (pullback.fst _ _))
    (p : ℕ) [Fact p.Prime] [Algebra c.F ℂ_[p]] (T T' : CDVR) (i : T.V →+* T'.V) (iF : T.Fr →+* T'.Fr)
    (hi : ∀ a, algebraMap T'.V T'.Fr (i a) = iF (algebraMap T.V T.Fr a))
    (io : c.F →+* T.Fr) (y₀ : IntFr Xo c T io) (k : letI := io.toAlgebra; T.Fr →ₐ[c.F] ℂ_[p]) (y : FrPt Xo c ℂ_[p])
    (hy : IsHTFrameCp p y₀ k y) (k' : T'.Fr →+* ℂ_[p]) (kO : T'.V →+* 𝓞_ℂ_[p])
    (hkO : ∀ a, algebraMap 𝓞_ℂ_[p] ℂ_[p] (kO a) = k' (algebraMap T'.V T'.Fr a)) (hk' : ∀ a, k' (iF a) = k a)
    (yT : Sp T'.V ⟶ Y.X) (yyT : Sp T'.Fr ⟶ Xo.XF c) (hT : spMap (algebraMap T'.V T'.Fr) ≫ yT = yyT ≫ Y.j)
    (hr : yyT = spMap iF ≫ (letI := io.toAlgebra; GlobalTheory.AllWt.ptF y₀.1)) :
    letI := H.starRing; ∃ (P : PtP E p) (π : P.G.left ⟶ Y.t.G.left) (ψ : P.A.A.left ⟶ Y.oF.t.G.left) (z : FrPt Xo c ℂ_[p]),
      PtAt Y (spMap kO ≫ yT) (spMap k' ≫ yyT) P π ψ ∧ GlobalTheory.AllWt.ptF y = spMap k' ≫ yyT ∧
        IsHTChange P (ψ ≫ ν.φ) z y := by sorry
