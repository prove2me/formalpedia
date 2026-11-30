-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.exists_etale_kummer_chern_class_cochain_of_degree_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:35:06.918047+00:00
-- url     : https://prove2.me/submissions/d16180c6-2045-40c3-9ff4-253086378241

import Definitions.hex_7b.hex_f4.Def_Development_EtaleCohomology_TateTwists_FirstChernSpecOfRepresentative
import Definitions.hex_2a.hex_fd.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleKummerChernClassCochainOfDegreeValues
import Theorems.hex_ed.hex_4a.Thm_LateralTheory_EtaleFoundations_vals_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (hmk : EvMk) (h1 : ExistsNaturalEtaleKummerChernClassDegreeOneValue) (h2 : ExistsNaturalEtaleKummerChernClassDegreeTwoValue) : ExistsEtaleKummerChernClassCochain := by
  intro q _ E L hi
  obtain ⟨a1, n1, e1⟩ := h1 q L hi
  obtain ⟨a2, n2, e2⟩ := h2 q L hi
  obtain ⟨α, hα⟩ := hmk (ZMod q) (vals a1 a2) (vals_nat a1 a2 n1 n2)
  refine ⟨α, ?_, ?_, ?_⟩
  · intro U x; rw [hα]; rfl
  · intro U x v hv; rw [hα]; exact e1 U x v hv
  · intro U x v w hv hw; rw [hα]; exact e2 U x v w hv hw
end LateralTheory.EtaleFoundations
