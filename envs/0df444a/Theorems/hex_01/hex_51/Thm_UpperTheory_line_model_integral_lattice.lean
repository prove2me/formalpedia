-- Prove2me | Theorems.hex_01.hex_51.Thm_UpperTheory_line_model_integral_lattice
-- name    : UpperTheory.line_model_integral_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:25:29.283267+00:00
-- url     : https://prove2.me/theorems/01513f53-6c0d-5225-9715-e31b188872df
-- title:
--   Upper Theory: line model integral lattice
-- statement:
--   The Upper Theory construction uses the line model integral lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LineModelIntegralLattice.lean#L217-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LineModelIntegralLattice.lean#L217-L329

import Mathlib
import Definitions.hex_59.hex_6c.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsValuationSubringBelow
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_f4.hex_66.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsChartOfMaximal
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_6f.hex_7d.Def_Development_AutomorphicArithmetic_DivisorFrames_LineModelIntegralLattice
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ConsGeo
open Formalism.MainNotions.DIV.Cons GlobalTheory.FieldPtGlue GlobalTheory.ShFam.Pad.Pull

theorem UpperTheory.line_model_integral_lattice :
    ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}, p.Prime → (p : ℂ) ∈ W.nonunits → ∀ (Z : LocM.Mdl Y i₀) (x : Letter Dw) (M : LineModel Z false (.inl (x.1, (x.2 : ℕ))) x) (K : Type) [Field K] (R : ValuationSubring K), Algebra.EssFiniteType ℤ K → ∀ (a : Sp R ⟶ Z.X) (φR : Z.i.c.F →+* R), a ≫ Z.s = spMap φR ≫ spMap (Z.i.c.V W).subtype → ∀ f : Vecs Dw (Y Z.i).t R, LocM.IsFrame (Y Z.i).t φR (a ≫ Z.π) f → ∀ (a₀ : Fin Z.m) (φ : Γ(Z.X, (Z.U a₀).1) →+* K), spMap φ ≫ Z.chart a₀ = spMap R.subtype ≫ a → ∀ t : Fin (Dw.mult x.1) → K, (∀ i, ∃ cf : Fin (Dw.mult x.1) → K, cf i = t i ∧ (∀ m, i < m → cf m = 0) ∧ IsCombAtG (Y Z.i).t (spMap R.subtype ≫ a ≫ Z.π) (f.bc R.subtype x.1) cf ((Z.fr a₀).bc φ x.1 i)) → ∀ i : Fin M.L.n, a (closedPoint R) ∈ M.L.U i → R.valuation (valF (spMap R.subtype ≫ a) _ (M.r a₀ i).val * t x.2) = 1 := by sorry
