-- Prove2me | Theorems.hex_10.hex_13.Thm_GlobalTheory_FieldPolyZ_exists_frChg_one_evR_eq
-- name    : GlobalTheory.FieldPolyZ.exists_frChg_one_evR_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:59:39.265426+00:00
-- url     : https://prove2.me/theorems/101346b2-6754-50e1-9190-df6705558898
-- title:
--   Field Poly Z: exists fr Chg one ev R eq
-- statement:
--   The Field Poly Z construction uses the exists fr Chg one ev R eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsHomogeneousSecZGenFix.lean#L230-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsHomogeneousSecZGenFix.lean#L230-L257

import Mathlib
import Definitions.hex_3a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedSectionExponentShift
import Definitions.hex_85.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHomogeneousSecZGenFix
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi wtOf cuspOn latOn normOn petOn GoodOn GoodW bergOn framesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LamT (CMPt)
open GlobalTheory GlobalTheory.FieldPolyZ
open GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT Formalism.L2.LamCM GlobalTheory.LamT.FieldPoly

theorem GlobalTheory.FieldPolyZ.exists_frChg_one_evR_eq : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (K : Type) [Field K] [Algebra c.F K] (y₀ y' : FrPt Xo c K)
    (Y : ∀ b : E →+* ℂ, Matrix (Fin (Dw.mult b)) (Fin (Dw.mult b)) K) (s : Kˣ),
    (∀ b, (Y b).det ≠ 0) → GlobalTheory.Frames.FrChg (fun b => (Y b).transpose) (s : K) y₀ y' →
    ∃ w₀ : FrPt Xo c K, GlobalTheory.Frames.FrChg (fun b => (Y b).transpose) 1 y₀ w₀ ∧
      ∀ (e : Formalism.L2.Pj.Ix Dw → ℤ), ∀ F ∈ GlobalTheory.AllWt.secZ Xo c e,
        evR Xo c F y' = (((s ^ e none : Kˣ)) : K) * evR Xo c F w₀ := by sorry
