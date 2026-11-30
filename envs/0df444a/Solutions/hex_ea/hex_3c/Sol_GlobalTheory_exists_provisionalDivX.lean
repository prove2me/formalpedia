-- Prove2me | solution 1 for GlobalTheory.exists_provisionalDivX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:15:52.536175+00:00
-- url     : https://prove2.me/submissions/e4bc69d9-1f38-41d7-9d97-25756653abdf

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_ab.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PointGlobalSectionsNeBot
import Definitions.hex_96.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalShimX
import Definitions.hex_bb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyRingHomComplexOfLeContinuum
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubRkOfPsiOfEqRkOfCEmb
import Definitions.hex_dd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFramesNormAtEqNorm
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Theorems.hex_c1.hex_d2.Thm_GlobalTheory_ProvisionalDivX_nonempty_mjForm
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_8d.hex_89.Thm_GlobalTheory_PointGeometry_exists_geo
import Theorems.hex_ce.hex_ca.Thm_GlobalTheory_WittFracComplex_nonempty_ringHom_complex
import Theorems.hex_7f.hex_52.Thm_GlobalTheory_nonempty_admissibleModel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
noncomputable section
open GlobalTheory
open ProvisionalDivX
namespace GlobalTheory
theorem _root_.solution : ∀ D : D7, (∀ j, 1 ≤ j → j ≤ D.R.m →
    ∃ (n : ℕ) (c : Module.Basis (Fin n) ℂ (D.what₂.Mj j)),
      ∀ v ∈ (D.what₂.MjLat j).gen, ∀ i, c.repr v i ∈ Set.range D.what₂.embLL) →
    ∃ X : DivX D, DV.KapRBase X := by
  intro D h
  obtain ⟨G, Y, -⟩ := GlobalTheory.PointGeometry.exists_geo D.what₂.LL
  exact ⟨provisionalDivX D G Y (fun p _ => (GlobalTheory.WittFracComplex.nonempty_ringHom_complex p).some)
    (fun p _ r => (GlobalTheory.nonempty_admissibleModel D p _ (max r 2) 1 (by omega)).some)
    (fun j => (nonempty_mjForm D j (h j)).some), rfl⟩
end GlobalTheory
