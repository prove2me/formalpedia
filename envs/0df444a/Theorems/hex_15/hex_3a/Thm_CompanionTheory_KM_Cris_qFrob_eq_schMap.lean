-- Prove2me | Theorems.hex_15.hex_3a.Thm_CompanionTheory_KM_Cris_qFrob_eq_schMap
-- name    : CompanionTheory.KM.Cris.qFrob_eq_schMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:06.923999+00:00
-- url     : https://prove2.me/theorems/153ae0c7-81c2-5634-96b9-5f0b22dca4f4
-- title:
--   Cris: q Frob eq sch Map
-- statement:
--   The Cris construction uses the q Frob eq sch Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/KatzMessingTheorem/QFrobEqSchMap.lean#L70-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/KatzMessingTheorem/QFrobEqSchMap.lean#L70-L81

import Definitions.hex_08.hex_ae.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_KatzMessingT
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_3a.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_QFrobEqSchMap
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison
open CompanionTheory CompanionTheory.KM CompanionTheory.KM.Cris
variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
variable {p}

theorem CompanionTheory.KM.Cris.qFrob_eq_schMap {f : ℕ} (hq : Fintype.card k = p ^ f) {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of k))
    (u : X ⟶ X) (hu : u ≫ q = q)
    (hF : ∀ (B₀ : CommRingCat.{0}) (y : Spec B₀ ⟶ X), y ≫ u = Spec.map (CommRingCat.ofHom (frbq p f (p_zero p q y))) ≫ y) :
    qFrob hq q = B.schMap u hu := by sorry
