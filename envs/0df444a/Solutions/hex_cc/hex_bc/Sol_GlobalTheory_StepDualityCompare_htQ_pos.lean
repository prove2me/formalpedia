-- Prove2me | solution 1 for GlobalTheory.StepDualityCompare.htQ_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:36.534429+00:00
-- url     : https://prove2.me/submissions/32f46bca-0ff8-44b9-83a8-bc702fb8cab0

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SaturatedDuality
import Definitions.hex_f9.hex_10.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SaturatedPerpDuality
import Definitions.hex_93.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FgOfHtNeZero
import Theorems.hex_0f.hex_a1.Thm_GlobalTheory_StepDualityCompare_totallyComplex
import Theorems.hex_76.hex_e7.Thm_GlobalTheory_StepDualityCompare_frm_det
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_ed.hex_df.Thm_Formalism_HN_quotRealize

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField
noncomputable section
namespace GlobalTheory.StepDualityCompare
open Formalism.MainNotions.S GlobalTheory.Count
private theorem fg_of_le_lamX (I : AutInst) (x : I.GA) (hfg : (lamX I x).FG)
    {S : Submodule (𝓞 I.E) (Fin I.n → I.E)} (h : S ≤ lamX I x) : S.FG := by
  have : IsNoetherian (𝓞 I.E) (lamX I x) := isNoetherian_of_fg_of_noetherian _ hfg
  have : IsNoetherian (𝓞 I.E) S := isNoetherian_of_le h
  exact Module.Finite.iff_fg.mp inferInstance
end GlobalTheory.StepDualityCompare
end
end

set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.StepDualityCompare
open Formalism.MainNotions.S GlobalTheory.Count
namespace GlobalTheory.StepDualityCompare
theorem _root_.solution (I : AutInst) (x : I.GA) (hfg : (lamX I x).FG) (S S' : Submodule (𝓞 I.E) (Fin I.n → I.E))
    (hS : GlobalTheory.IndefiniteRowSideFullHecke.SaturatedPerpDuality.SatIn I x S) (hS' : S' ≤ lamX I x) (h : S ≤ S') :
    0 < Formalism.HN.htQ (bas I) (frm I x) S' S := by
  have := totallyComplex I
  obtain ⟨κ, _, _, b'', X'', hX'', -, hq⟩ := Formalism.HN.quotRealize I.E (Fin I.n → I.E) (Fin I.n) (bas I)
    (frm I x) (frm_det I x) (lamX I x) S hfg hS
  rw [(hq S' h hS').1]
  exact (Formalism.HN.plLat I.E _ κ b'' X'' hX'' _ ((fg_of_le_lamX I x hfg hS').map _)).2.2
end GlobalTheory.StepDualityCompare
