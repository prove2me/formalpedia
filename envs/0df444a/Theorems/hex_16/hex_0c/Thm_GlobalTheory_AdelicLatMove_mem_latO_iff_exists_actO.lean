-- Prove2me | Theorems.hex_16.hex_0c.Thm_GlobalTheory_AdelicLatMove_mem_latO_iff_exists_actO
-- name    : GlobalTheory.AdelicLatMove.mem_latO_iff_exists_actO
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:15:40.049701+00:00
-- url     : https://prove2.me/theorems/160c837a-35db-5b6a-a066-9a0f0c9de7f5
-- title:
--   Adelic Lat Move: mem lat O iff exists act O
-- statement:
--   The Adelic Lat Move construction uses the mem lat O iff exists act O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemLatOIffExistsActO.lean#L253-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemLatOIffExistsActO.lean#L253-L260

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.AdelicLatMove
variable {D : D7}

theorem GlobalTheory.AdelicLatMove.mem_latO_iff_exists_actO : ∀ (D : D7) (S T : HSp D) (g : GA D S) (h : GA D T) (ΛS ΛS' : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT ΛT' : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (βS βS' : GL (Fin S.rank) (EAf D)) (βT βT' : GL (Fin T.rank) (EAf D)), Formalism.L2.DIV.IsFrame βS ΛS → Formalism.L2.DIV.IsFrame βS' ΛS' → Formalism.L2.DIV.IsFrame βT ΛT → Formalism.L2.DIV.IsFrame βT' ΛT' → Submodule.IsLattice D.host.E ΛS → Submodule.IsLattice D.host.E ΛS' → Submodule.IsLattice D.host.E ΛT → Submodule.IsLattice D.host.E ΛT' → βS'.val = (mt S g).map (toEAf D) * βS.val → βT'.val = (mt T h).map (toEAf D) * βT.val → ∀ u : WO S T, u ∈ (latO S T (ΛS' : Set (Fin S.rank → D.host.E)) (ΛT' : Set (Fin T.rank → D.host.E)) fun _ => True) ↔ ∃ u₀ ∈ (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True), u = actO S T g h u₀ := by sorry
