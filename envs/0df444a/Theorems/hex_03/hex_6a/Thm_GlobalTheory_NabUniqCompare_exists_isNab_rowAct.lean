-- Prove2me | Theorems.hex_03.hex_6a.Thm_GlobalTheory_NabUniqCompare_exists_isNab_rowAct
-- name    : GlobalTheory.NabUniqCompare.exists_isNab_rowAct
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:51:44.234823+00:00
-- url     : https://prove2.me/theorems/036a08c5-216f-4553-bc40-2a674ce3b9c9
-- title:
--   Nab Uniq Compare: exists is Nab row Act
-- statement:
--   The Nab Uniq Compare construction uses the exists is Nab row Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/XLaterHarmonicNotMemSpan.lean#L286-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/XLaterHarmonicNotMemSpan.lean#L286-L352

import Mathlib
import Definitions.hex_52.hex_9d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndSt
import Definitions.hex_d0.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_HarmonicChartValues
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_49.hex_64.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicSumTriangularFrameChange
import Definitions.hex_ad.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InvariantOperatorValueTriangularChange
import Definitions.hex_9b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUnique
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqZeroOfFischSelf
import Definitions.hex_b1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_XLaterHarmonicNotMemSpan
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
open GlobalTheory GlobalTheory.NabUniqCompare
open AlgebraicGeometry CategoryTheory NumberField
open Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.HarmonicSystemChartValues
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
open GlobalTheory.RowSpan

theorem GlobalTheory.NabUniqCompare.exists_isNab_rowAct [StarRing (𝓞 E)] {nab : NabV Xo c} (h : IsNab Xo c nab) {S : Type} [CommRing S]
    [Algebra c.F S] (y : FrPt Xo c S) (ho u' h1 h2 h3 s' h4)
    (g : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) c.F) (hdet : ∀ τ, IsUnit (g τ).det)
    (hcomb : ∀ τ i, IsCombAt y.x (y.u τ) (fun j => algebraMap c.F S (g τ i j)) (u' τ i)) :
    ∃ nab₁ : NabV Xo c, IsNab Xo c nab₁ ∧ ∀ (k n : ℕ) (F : Fin n → SecAt Xo c y k)
      (P : MvPolynomial (LtN Dw n) c.F), sysVal Xo c nab y k F (rowAct g P) =
        sysVal Xo c nab₁ (⟨y.x, ho, u', h1, h2, h3, s', h4⟩ : FrPt Xo c S) k F P := by sorry
