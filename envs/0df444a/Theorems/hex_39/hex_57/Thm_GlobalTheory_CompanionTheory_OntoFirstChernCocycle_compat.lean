-- Prove2me | Theorems.hex_39.hex_57.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_compat
-- name    : GlobalTheory.CompanionTheory.OntoFirstChernCocycle.compat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:20:39.58648+00:00
-- url     : https://prove2.me/theorems/39576896-c09b-56fd-adae-932ed7938331
-- title:
--   Onto First Chern Cocycle: compat
-- statement:
--   The Onto First Chern Cocycle construction uses the compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLogCocycleD.lean#L66-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLogCocycleD.lean#L66-L87

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
import Definitions.hex_bd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLogCocycleD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.ConeUnit
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoFirstChernCocycle
variable {K : Type} [CommRing K] {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of K)}

theorem GlobalTheory.CompanionTheory.OntoFirstChernCocycle.compat (D : E.LineData Y) {T T' : Thick (smFun Y q)} (φ : T ⟶ T') (p e : Pt T ⟶ D.Y) (p' e' : Pt T' ⟶ D.Y)
    (hpe : p ≫ D.f = e ≫ D.f) (hpe' : p' ≫ D.f = e' ≫ D.f) (hqp : (qm φ ≫ p) ≫ D.f = p' ≫ D.f) (hee : qm φ ≫ e = e')
    (w : T'.Bˣ) (t : T.Bˣ) (t' : T'.Bˣ)
    (hw : Ideal.Quotient.mk T'.J (w : T'.B) = gam T' (D.u (qm φ ≫ p) p' hqp : Γ(Pt T', ⊤)))
    (ht : Ideal.Quotient.mk T.J (t : T.B) = gam T (D.u p e hpe : Γ(Pt T, ⊤)))
    (ht' : Ideal.Quotient.mk T'.J (t' : T'.B) = gam T' (D.u p' e' hpe' : Γ(Pt T', ⊤))) :
    ((w * (t' * (Units.map φ.φ.toMonoidHom t)⁻¹) : T'.Bˣ) : T'.B) - 1 ∈ T'.J := by sorry
