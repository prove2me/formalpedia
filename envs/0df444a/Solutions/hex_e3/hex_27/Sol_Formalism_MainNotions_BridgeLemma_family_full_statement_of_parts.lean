-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_full_statement_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:06:00.784533+00:00
-- url     : https://prove2.me/submissions/ba5a4523-e54e-47cd-bf13-5716ec75394f

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cres : ℝ) (n₀ : ℕ) (A Cb C c cb : ℝ)
    (i0 : FamilyFormulaStatement Fm) (i1 : PeriodFamilyStatement Fm) (i2 : FamilyIntegrabilityOfDecay Fm) (i3 : FamilyAbstractProjector Fm) (i4 : FamilyLocalProjectorOfAbstractProjector Fm)
    (i5 : DeterminantValueFamily Fm n₀ A Cb) (i6 : FlatLineDegreeFamilyStatement Fm Cres n₀ A Cb C c cb) : KudlaFamilyStatement Fm Cres n₀ A Cb C c cb := by
  intro hA
  have a1 : admF1 Fm := fun x i => (hA x i).1
  have a2 : admF2 Fm := fun x i => (hA x i).2.1
  have a3 : admF3 Fm := fun x i => (hA x i).2.2.1
  have a4 : admF4 Fm := fun x i => (hA x i).2.2.2.1
  have a5 : admF5 Fm := fun x i => (hA x i).2.2.2.2.1
  have a6 : admF6 Fm := fun x i => (hA x i).2.2.2.2.2.1
  have a7 : admF7 Fm Cres := fun x i => (hA x i).2.2.2.2.2.2.1
  have a8 : admF8 Fm := fun x i => (hA x i).2.2.2.2.2.2.2
  have p0 := i0 ⟨a2, a3⟩
  have p1 := i1 p0
  have p2 := i2 p1
  have p4 := i4 a1 p2 i3
  have p5 := i5 ⟨a1, a6, a8⟩ p1 p4
  exact ⟨p0, p1, p2, i3, p4, p5, i6 ⟨a4, a5, a6, a7, a8⟩ p1 p5⟩
end Formalism.MainNotions.BridgeLemma
