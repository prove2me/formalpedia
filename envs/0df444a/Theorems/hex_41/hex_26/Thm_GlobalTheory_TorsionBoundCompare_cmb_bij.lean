-- Prove2me | Theorems.hex_41.hex_26.Thm_GlobalTheory_TorsionBoundCompare_cmb_bij
-- name    : GlobalTheory.TorsionBoundCompare.cmb_bij
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:28:16.425055+00:00
-- url     : https://prove2.me/theorems/4126b313-e471-4be5-b0a2-3836ff26f380
-- title:
--   Torsion Bound Compare: cmb bij
-- statement:
--   The Torsion Bound Compare construction uses the cmb bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsoluteGaloisMemFixingSubgroupMaxUnramified.lean#L41-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsoluteGaloisMemFixingSubgroupMaxUnramified.lean#L41-L52

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_bb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescentStatement
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStableStatement
import Definitions.hex_ad.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpenStatement
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteGaloisMemFixingSubgroupMaxUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
variable {Z O R M J ι : Type} [CommRing Z] [CommRing O] [CommRing R] [Algebra Z O] [Algebra Z R]
  [AddCommGroup M] [Module O M] [Fintype J] [Fintype ι] (o : Module.Basis J Z O) {r : ℕ}
  (e : Fin r ≃ ι × J)

theorem GlobalTheory.TorsionBoundCompare.cmb_bij (m : ι → (O ⊗[Z] R) ⊗[O] M) (h1 : LinearIndependent (O ⊗[Z] R) m)
    (h2 : Submodule.span (O ⊗[Z] R) (Set.range m) = ⊤) :
    Function.Bijective (cmb (fun k => o (e k).2 • m (e k).1)) := by sorry
