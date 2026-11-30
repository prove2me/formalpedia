-- Prove2me | solution 1 for GlobalTheory.SenLines.isUnit_q_of_associated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:02:25.660919+00:00
-- url     : https://prove2.me/submissions/70d0f761-21ff-4fd8-aa69-7f6fa6ba131d

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_6d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantCoboundaries
import Definitions.hex_8c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntAlgebraMapInjectiveOfCharZero
import Definitions.hex_11.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivXAddC
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubstInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.SenLines GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.CycFr GlobalTheory.WachTie
open GlobalTheory GlobalTheory.SenLines
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) {l : ℕ}
namespace GlobalTheory.SenLines
theorem _root_.solution {m : ℕ} (h : Associated W.π₀₁ (X ^ m)) :
    IsUnit (algebraMap (LetA O n) W.EE (W.π₀ + ((PD.p : ℕ) : LetA O n))) := by
  obtain ⟨w, hw⟩ := h.symm
  have e : (W.π₀ : LetA O n) = letπ ^ m * fun _ => (w : O⟦X⟧) := funext fun _ => hw.symm
  have hu : IsUnit (algebraMap (LetA O n) W.EE W.π₀) := by
    rw [e, map_mul, map_pow]
    exact (W.EE_π.pow _).mul (IsUnit.map _ (Pi.isUnit_iff.2 fun _ => w.isUnit))
  haveI := W.EE_complete
  have hJ := IsAdicComplete.le_jacobson_bot (Ideal.span {((PD.p : ℕ) : W.EE)})
    (Ideal.mem_span_singleton_self _)
  obtain ⟨u, hu⟩ := hu
  have h1 := (Ideal.mem_jacobson_bot.1 hJ (↑u⁻¹ : W.EE)).mul u.isUnit
  rw [map_add, map_natCast, ← hu]
  convert h1 using 1
  rw [add_mul, mul_assoc, Units.inv_mul]; ring
end GlobalTheory.SenLines
