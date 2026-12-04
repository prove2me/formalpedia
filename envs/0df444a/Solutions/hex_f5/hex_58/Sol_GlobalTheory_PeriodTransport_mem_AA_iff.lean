-- Prove2me | solution 1 for GlobalTheory.PeriodTransport.mem_AA_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:29:03.583572+00:00
-- url     : https://prove2.me/submissions/5f9fbffd-0dc8-4ad0-9285-e6314ef75e4b

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_d1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoSelfDualAndPeriodLatticesAgree
import Theorems.hex_33.hex_12.Thm_GlobalTheory_IdealTransport_mem_trI
import Theorems.hex_7c.hex_08.Thm_GlobalTheory_IdealTransport_trI_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
open GlobalTheory.IdealTransport GlobalTheory.InertSign GlobalTheory.ThetaLatImage
noncomputable section
open GlobalTheory GlobalTheory.PeriodTransport
variable {X : Fields} {D : D7} (s : Seam D X)
namespace GlobalTheory.PeriodTransport
theorem _root_.solution {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ)
    (t : D.host.E) : t ∈ Iid D cc ↔ s.iE.symm t ∈ (ambOf s B χ cD).AA := by
  rw [← mem_trI]
  change _ ↔ t ∈ trI s.iE (Submodule.span _ _)
  rw [trI_span, Iid]
  congr! 2
  ext u
  constructor
  · rintro ⟨c, hc, a, ha, rfl⟩
    exact ⟨_, ⟨c, hc, a, ha, rfl⟩, s.iE.apply_symm_apply _⟩
  · rintro ⟨_, ⟨c, hc, a, ha, rfl⟩, rfl⟩
    exact ⟨c, hc, a, ha, s.iE.apply_symm_apply _⟩
end GlobalTheory.PeriodTransport
