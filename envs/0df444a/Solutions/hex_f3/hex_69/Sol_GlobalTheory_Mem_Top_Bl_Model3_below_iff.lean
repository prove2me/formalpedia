-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.Model3.below_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T15:18:55.899048+00:00
-- url     : https://prove2.me/submissions/1c1e3510-c93c-4026-acab-5e112448f765

import Mathlib
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepColWPinned
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ad.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemNonzeroPlacesOfResidueChar
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.Model3
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
namespace GlobalTheory.Mem.Top.Bl.Model3
theorem _root_.solution (D : D7) (v v' : D.what₂.places.Pl) : Below D D v v' ↔ v = v' := by
  constructor
  · intro h
    apply D.plEq.injective
    exact HeightOneSpectrum.ext (Ideal.ext fun x => h x x rfl)
  · rintro rfl x x' e
    have : x = x' := Subtype.ext (D.what₂.embLL.injective e)
    rw [this]
end GlobalTheory.Mem.Top.Bl.Model3
