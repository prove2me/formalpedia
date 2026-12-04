-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbCut.adj_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:28:15.689308+00:00
-- url     : https://prove2.me/submissions/df963e76-8f93-40ce-ade0-79a30d3da361

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.Pf.LocOrbCut
theorem _root_.solution (R : Subring E) {n : ℕ} (l : Matrix (Fin n) (Fin n) E) (h : ∀ a b, l a b ∈ R) (i j : Fin n) :
    l.adjugate i j ∈ R := by
  have e : l = R.subtype.mapMatrix (Matrix.of fun a b => (⟨l a b, h a b⟩ : R)) := by ext; rfl
  rw [e, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact Subtype.property _
end Formalism.L2.SG.Pf.LocOrbCut
