-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.LayerTwoModel.under_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T11:48:49.5474+00:00
-- url     : https://prove2.me/submissions/c177875f-9a78-4479-b813-86811cf07430

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTiedOfIsRecG
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.LayerTwoModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
open Formalism.MainNotions.G Formalism.UG Formalism.L2.Forms Formalism.L2.G
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
namespace GlobalTheory.Mem.Top.Bl.LayerTwoModel
theorem _root_.solution (w : ColW B f T) {p : ℕ} {v : HeightOneSpectrum (𝓞 B.host.F)} (hv : (p : 𝓞 B.host.F) ∈ v.asIdeal) :
    (p : 𝓞 B.host.K) ∈ ((show HeightOneSpectrum (𝓞 B.host.E) from w.I.sel v).under (𝓞 B.host.K)).asIdeal := by
  have h := w.ok.sel_ok v
  rw [← h] at hv
  have h1 : algebraMap (𝓞 B.host.F) (𝓞 B.host.E) (p : 𝓞 B.host.F) ∈ (w.I.sel v).asIdeal := hv
  show algebraMap (𝓞 B.host.K) (𝓞 B.host.E) (p : 𝓞 B.host.K) ∈ (w.I.sel v).asIdeal
  rw [map_natCast] at h1 ⊢
  exact h1
end GlobalTheory.Mem.Top.Bl.LayerTwoModel
