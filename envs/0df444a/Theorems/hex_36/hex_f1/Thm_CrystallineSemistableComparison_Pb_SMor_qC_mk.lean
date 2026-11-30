-- Prove2me | Theorems.hex_36.hex_f1.Thm_CrystallineSemistableComparison_Pb_SMor_qC_mk
-- name    : CrystallineSemistableComparison.Pb.SMor.qC_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:57:16.926884+00:00
-- url     : https://prove2.me/theorems/36f135e5-fd41-50ff-8e21-02f37fe75dfb
-- title:
--   SMor: q C mk
-- statement:
--   The SMor construction uses the q C mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/CapOComp.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/CapOComp.lean#L32-L33

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_b9.hex_fd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DpZeroRight
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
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
open CategoryTheory AlgebraicGeometry TensorProduct
universe w w' v u v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {R' : Type} [CommRing R'] {C' : Type u'} [Category.{v'} C']
  {Φ : PDF R C} {Φ' : PDF R' C'} {σ : R →+* R'}

theorem CrystallineSemistableComparison.Pb.SMor.qC_mk (m : SMor Φ Φ' σ) (c : R') {b : IdF Φ.A} {b' : IdF Φ'.A} (hb : m.LeC c b b') (T : C') (x) :
    m.qC c hb T (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap R' _ c * m.ρ T x) := by sorry
