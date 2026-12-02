-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_linkAdmT_ofN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:26:13.619079+00:00
-- url     : https://prove2.me/submissions/b23f7772-0f1e-426e-a72f-c9feec6dc468

import Definitions.hex_a6.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RndLinkAdmTOf
import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Theorems.hex_7e.hex_54.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_roundUpN
import Theorems.hex_8b.hex_4f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_roundDnN
import Theorems.hex_73.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_admissible_of_split_and_round_trips


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution
    (h : ∀ (D : D7) (u : D.what₂.Word) (Tf : FormsTied D u), ChiFin Tf →
      UpNat Tf ∧ DnNat Tf ∧ RUpLocM Tf ∧ RDnLocM Tf ∧ SplitAtT Tf.atT) :
    LinkAdmT := by
  apply admissible_of_split_and_round_trips
  · intro D u Tf hc; exact (h D u Tf hc).2.2.2.2
  · rintro D u ⟨Tf, hc⟩
    obtain ⟨h1, h2, h3, h4, _⟩ := h D u Tf hc
    exact ⟨rnd_roundUpN Tf h1 h2 h3, rnd_roundDnN Tf h1 h2 h4⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
