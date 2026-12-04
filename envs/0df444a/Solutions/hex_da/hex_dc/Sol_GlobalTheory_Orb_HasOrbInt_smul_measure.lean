-- Prove2me | solution 1 for GlobalTheory.Orb.HasOrbInt.smul_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:12:49.28151+00:00
-- url     : https://prove2.me/submissions/298b03a1-c128-4fd1-93dd-e11d98c25bfe

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Theorems.hex_84.hex_04.Thm_GlobalTheory_Orb_IsCharFn_smul_measure
import Theorems.hex_12.hex_8e.Thm_GlobalTheory_Orb_orbInt_smul_left
import Theorems.hex_0d.hex_7f.Thm_GlobalTheory_Orb_quotMeas_smul_left
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AdelicU GlobalTheory.OpTrace NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff InnerProductSpace Matrix
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H n V W : Type} [Group H] [TopologicalSpace H] [Fintype n] [DecidableEq n] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [MeasurableSpace H]
  {ι : H →* Matrix n n ℂ} {μ : Measure H} {c : ℝ≥0}
variable [CompleteSpace V] [CompleteSpace W]
variable [BorelSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H]
  [μ.IsHaarMeasure]
namespace GlobalTheory.Orb
namespace HasOrbInt
theorem _root_.solution {γ : H} {dt : Measure (cent γ)} [dt.IsHaarMeasure] [dt.IsMulRightInvariant]
    {f : H → ℂ} {x : ℂ} (h : HasOrbInt μ γ dt f x) (c : ℝ≥0) : HasOrbInt (c • μ) γ dt f (c * x) := by
  refine ⟨?_, (orbInt_smul_left c).trans (congrArg _ h.2)⟩
  rw [show c • μ = (c : ℝ≥0∞) • μ from rfl, quotMeas_smul_left (isClosed_cent γ)]
  exact h.1.smul_measure ENNReal.coe_ne_top
end HasOrbInt
end GlobalTheory.Orb
