-- Prove2me | solution 2 for GlobalTheory.SeamTransport.matE_mem_RL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:16.828398+00:00
-- url     : https://prove2.me/submissions/d5ccea17-1e72-49d8-bdcc-4acb82613232

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_ac.hex_9f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_ZeroDimA
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespond
import Theorems.hex_84.hex_1c.Thm_GlobalTheory_SeamTransport_matE_smul
import Theorems.hex_ba.hex_db.Thm_GlobalTheory_SeamTransport_matE_smul_int
import Theorems.hex_35.hex_f1.Thm_GlobalTheory_SeamTransport_matE_mem_homL
import Theorems.hex_62.hex_3a.Thm_GlobalTheory_SeamTransport_mem_Iid
import Theorems.hex_1c.hex_64.Thm_GlobalTheory_IdealTransport_mem_span_image
import Theorems.hex_47.hex_f6.Thm_GlobalTheory_IdealTransport_span_image_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory.IdealTransport GlobalTheory.ThetaLatImage
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SeamTransport
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ)
namespace GlobalTheory.SeamTransport
theorem _root_.solution (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (x : HomE X.E a b) :
    matE s a b x ∈ GlobalTheory.InertSign.RL D cc (s.lat N) (s.lat N') ↔ x ∈ perO (ambOf s B χ cD).AA N N' := by
  have : GlobalTheory.InertSign.RL D cc (s.lat N) (s.lat N') =
      Submodule.span (𝓞 D.host.E) (matE s a b '' (perO (ambOf s B χ cD).AA N N' : Set (HomE X.E a b))) := by
    refine Eq.trans ?_ (span_image_span (RingOfIntegers.mapRingEquiv s.iE) (matE s a b) (matE_smul_int s) _).symm
    refine congrArg (Submodule.span (𝓞 D.host.E)) ?_
    ext z
    constructor
    · rintro ⟨t, ht, A, hA, rfl⟩
      obtain ⟨t, rfl⟩ := s.iE.surjective t
      obtain ⟨A, rfl⟩ := (matE s a b).surjective A
      exact ⟨_, ⟨t, (mem_Iid s B χ cD t).1 ht, A, (matE_mem_homL s N N' A).1 hA, rfl⟩, matE_smul s t A⟩
    · rintro ⟨_, ⟨t, ht, A, hA, rfl⟩, rfl⟩
      exact ⟨_, (mem_Iid s B χ cD t).2 ht, _, (matE_mem_homL s N N' A).2 hA, matE_smul s t A⟩
  rw [this, mem_span_image (RingOfIntegers.mapRingEquiv s.iE) (matE s a b) (matE_smul_int s), AddEquiv.symm_apply_apply]
end GlobalTheory.SeamTransport
