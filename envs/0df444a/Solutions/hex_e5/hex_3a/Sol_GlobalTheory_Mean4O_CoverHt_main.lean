-- Prove2me | solution 1 for GlobalTheory.Mean4O.CoverHt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:33:13.594349+00:00
-- url     : https://prove2.me/submissions/b72038b3-c279-427c-822a-f417ac2fe627

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_28.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatValEqValAt
import Definitions.hex_31.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEquationsHeightSum
import Definitions.hex_1f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEmbeddingsCard
import Definitions.hex_73.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointAlgebraic
import Definitions.hex_67.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointsEquivFibre
import Definitions.hex_69.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSectionExtension
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Theorems.hex_49.hex_7c.Thm_GlobalTheory_Mean4O_CoverHt_isAlgPt
import Theorems.hex_90.hex_aa.Thm_GlobalTheory_Mean4O_CoverHt_height_eq
import Theorems.hex_a7.hex_39.Thm_GlobalTheory_Mean4O_GeomPt_isAlgPt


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CoverHt
variable {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y)
namespace GlobalTheory.Mean4O.CoverHt
theorem _root_.solution : GlobalTheory.Published.ArExists → ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (V : Cover Y)
    (A : Adl C Y) (L : HermLB V.p) (k : ℕ) (w : V.G), IsClosed ({w} : Set V.G) → V.Induces A L k →
    IsAlgPt (V.j w) ∧ IsPtHt L (V.j w) ((k : ℝ) * ((A.n : ℕ) : ℝ) * A.ht (V.π w)) := by
  intro HE F _ _ C Y V A L k w hw hL
  obtain ⟨h, H⟩ := (HE _ V.X V.p _ V.ar).1 L
  exact ⟨isAlgPt V w hw, h, H, height_eq V hL hw H⟩
end GlobalTheory.Mean4O.CoverHt
