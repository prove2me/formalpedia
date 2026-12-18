-- Prove2me | Theorems.hex_1a.hex_de.Thm_GlobalTheory_ChernWeilLine_int_topPow_eq_interPoly
-- name    : GlobalTheory.ChernWeilLine.int_topPow_eq_interPoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:47:16.562172+00:00
-- url     : https://prove2.me/theorems/1ade79f5-9d7c-527d-b729-712c7577fd39
-- title:
--   Chern Weil Line: int top Pow eq inter Poly
-- statement:
--   The Chern Weil Line construction uses the int top Pow eq inter Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereIntersectionPolynomial.lean#L66-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereIntersectionPolynomial.lean#L66-L82

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_f1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameFormOfLeviCombinationStatement
import Definitions.hex_53.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopChartIndependentStatement
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialCombinationChartStatement
import Definitions.hex_93.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartIndependentDegreePotentialStatement
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGramStatement
import Definitions.hex_c6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereIntersectionPolynomial
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped Classical
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts
  GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.ChernWeilLine

theorem GlobalTheory.ChernWeilLine.int_topPow_eq_interPoly : GlobalTheory.Published.GoodChernNumbers → ∀ {F : Type} [Field F] [NumberField F]
    {Y : GlobalTheory.ProjVar.Var F} {e : ℕ} {M : Man e} (I : ManIs M Y), Y.dim = e → ∀ {ι : Type} [Fintype ι] {Δ : ι → Y.Dv}
    (m : ∀ i σ, (GlobalTheory.TrueGeo.cxSt F).Met Y σ (Δ i)) (t : ι → ℝ) (P : M.Pot), I.FormOf m t P →
    M.int (fun _ => P) (fun _ _ => 1) = Y.interPoly Δ ((∑ i, MvPolynomial.C (t i) * MvPolynomial.X i) ^ e) := by sorry
