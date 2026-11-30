-- Prove2me | solution 1 for GlobalTheory.Cusp.IsoFlag.mem_unip_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:13:43.436126+00:00
-- url     : https://prove2.me/submissions/9341644c-bda9-439f-a9af-ba0f2ed2f1bf

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Theorems.hex_1e.hex_b6.Thm_GlobalTheory_Cusp_mem_trivOn_of_adelic
import Theorems.hex_cc.hex_aa.Thm_GlobalTheory_Cusp_IsoFlag_mapH_mem_unip

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open GlobalTheory.Cusp.IsoFlag
variable {V : HSpace E} (𝔉 : IsoFlag V)
open GlobalTheory.AdelicU
variable (hc : CMData F E)
variable {𝔉 hc} {g : GAd hc.sig V.gram}
namespace GlobalTheory.Cusp.IsoFlag
theorem _root_.solution : g ∈ 𝔉.unip hc (AF F) ↔ (∀ w, projArch hc.sig V.gram w g ∈ 𝔉.unip hc w.Completion) ∧
    ∀ v, proj hc.sig V.gram v g ∈ 𝔉.unip hc (Fv F v) :=
  ⟨fun h => ⟨fun _ => mapH_mem_unip _ h, fun _ => mapH_mem_unip _ h⟩, fun h => mem_unip.2 ⟨fun i =>
    mem_trivOn_of_adelic (𝔉.le_succ i) (fun w => (mem_unip.1 (h.1 w)).1 i) fun v => (mem_unip.1 (h.2 v)).1 i,
    mem_trivOn_of_adelic 𝔉.iso (fun w => (mem_unip.1 (h.1 w)).2) fun v => (mem_unip.1 (h.2 v)).2⟩⟩
end GlobalTheory.Cusp.IsoFlag
