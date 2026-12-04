-- Prove2me | solution 1 for PositivityTheory.ThK.augAt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:43:47.109473+00:00
-- url     : https://prove2.me/submissions/71470070-0cdd-4a19-bd84-00b4b9c310de

import Definitions.hex_4f.hex_77.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_CompDef
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
namespace PositivityTheory.ThK
theorem _root_.solution {X : Spc F E n} {W : Spc F E d} (om : Rep σ X W) (v : Pl F) : augAt om v ≤ SB _ :=
  Submodule.span_le.2 (by rintro _ ⟨g, -, φ, hφ, φ₁, h₁, -, rfl⟩; exact sub_mem h₁ hφ)
end PositivityTheory.ThK
