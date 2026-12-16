-- Prove2me | Theorems.hex_44.hex_ac.Thm_GlobalTheory_LocM_Tower_exists_lower
-- name    : GlobalTheory.LocM.Tower.exists_lower
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T22:56:58.28651+00:00
-- url     : https://prove2.me/theorems/44ac4d7c-9d7d-5e38-95fa-513f8395acad
-- title:
--   Tower: exists lower
-- statement:
--   The Tower construction uses the exists lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTowerHolds.lean#L146-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTowerHolds.lean#L146-L164

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_6f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartEmbeddingHoldsStatement
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartRootsHoldsStatement
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniquePoint
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_68.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTowerHolds
import Theorems.hex_36.hex_b8.Thm_GlobalTheory_SS_Ord_exists_lower
import Theorems.hex_93.hex_4b.Thm_GlobalTheory_UT_NullV_exists_lower
import Theorems.hex_32.hex_96.Thm_GlobalTheory_UT_PrimGen_exists_lower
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.Ex GlobalTheory.FullPoint MonObj
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Tower
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {D : Datum H}
variable {Xo : ∀ l : Geo.Tor.Level H, Moduli D l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W}

theorem GlobalTheory.LocM.Tower.exists_lower {i i' : Idx H p} {τ : (Y i').X ⟶ (Y i).X} {mu : SABMap (Y i').t (Y i).t τ} (hl : i.l.Dvd i'.l)
    (h : IsTrans i i' τ mu) {K : Type} [Field K] (f : i.c.F →+* K) (f' : i'.c.F →+* K)
    (hf : ∀ (x : i.c.F) (x' : i'.c.F), (x' : ℂ) = x → f' x' = f x) {y' : Sp K ⟶ (Xo i'.l).XF i'.c}
    (hy : y' ≫ pullback.snd _ _ = spMap f') {o : Full D K} (ho : IsFibre (Y i').oF y' o) :
    ∃ y : Sp K ⟶ (Xo i.l).XF i.c, (y ≫ pullback.snd _ _ = spMap f ∧ IsFibre (Y i).oF y o) ∧
      y' ≫ (Y i').j ≫ τ = y ≫ (Y i).j := by sorry
