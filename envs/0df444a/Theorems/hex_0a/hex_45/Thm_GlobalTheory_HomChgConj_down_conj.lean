-- Prove2me | Theorems.hex_0a.hex_45.Thm_GlobalTheory_HomChgConj_down_conj
-- name    : GlobalTheory.HomChgConj.down_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:19:41.391929+00:00
-- url     : https://prove2.me/theorems/0a455d9b-89ae-59cd-9f25-0264ccadf8be
-- title:
--   Hom Chg Conj: down conj
-- statement:
--   The Hom Chg Conj construction uses the down conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOfSmooth.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOfSmooth.lean#L47-L58

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_a7.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfSmooth
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_f1.hex_9e.Thm_GlobalTheory_ShFam_ConjMet_down_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
open MvPolynomial GlobalTheory.ArInt
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
open GlobalTheory GlobalTheory.HomChgConj

theorem GlobalTheory.HomChgConj.down_conj {F : Type} [Field F] [NumberField F] {Y : Var F} {V : Cover Y} {e : ℕ} {M : Man e} {I : ManIs M Y}
    {ε : (𝓞 F →+* ℂ) → Fin (M.n + 1)} {π : ∀ σ, CxPts V.p σ → M.X (ε σ)}
    (hd : V.IsDown I ε π) {σ σ' : 𝓞 F →+* ℂ} {z : CxPts V.p σ} {z' : CxPts V.p σ'}
    (h : z'.1 = spMap (starRingEnd ℂ) ≫ z.1) :
    (I.pt _ (π σ' z')).1 = spMap (starRingEnd ℂ) ≫ (I.pt _ (π σ z)).1 := by sorry
