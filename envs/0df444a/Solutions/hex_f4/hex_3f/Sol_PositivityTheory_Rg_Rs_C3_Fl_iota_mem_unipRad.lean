-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.C3.Fl.iota_mem_unipRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:39:21.879853+00:00
-- url     : https://prove2.me/submissions/5a2827c9-d28a-4110-bd24-5197ce033a77

import Definitions.hex_67.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_FlDefs
import Definitions.hex_0f.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_AwayPartMulIotaWPart
import Theorems.hex_81.hex_34.Thm_PositivityTheory_Rg_Rs_C3_Fl_cornerGL_mem_unipRad
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.C3 PositivityTheory.Rg.Rs.C3.Fl
variable {E : Type} [Field E] [NumberField E]
variable {N : ℕ} {w : HeightOneSpectrum (𝓞 E)}
variable {c : ℕ} {n : Fin c → ℕ} (h : ∑ i, n i = N)
namespace PositivityTheory.Rg.Rs.C3.Fl
theorem _root_.solution {u : GL (Fin N) (w.adicCompletion E)} (hu : u ∈ unipRad (w.adicCompletion E) (stdBlocks n h)) :
    iota N w u ∈ unipRad (Ad E) (stdBlocks n h) := by
  change cornerGL N (sFin E) (cornerGL N (sLoc E w) u) ∈ _
  exact cornerGL_mem_unipRad _ _ (cornerGL_mem_unipRad _ _ hu)
end PositivityTheory.Rg.Rs.C3.Fl
