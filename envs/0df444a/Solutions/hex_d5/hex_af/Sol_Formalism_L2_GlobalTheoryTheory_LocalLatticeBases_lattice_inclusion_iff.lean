-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.lattice_inclusion_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:31:52.192571+00:00
-- url     : https://prove2.me/submissions/57b72649-a0e8-4752-8d6d-ac8ee1675e9b

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
import Theorems.hex_ff.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_emb_tpow_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution : WeightLatticeInclusion D u ↔ BwIncl D u := by
  constructor
  · intro h w hw i hi hs v hv x hx
    obtain ⟨y, hy, he⟩ := h w hw i hi hs v hv x hx
    have hxy : ((D.mem u).A.T : D.what₂.LL) ^ (2 * Wt D u ((D.fm u).tauOf w v) + D.R.t) • x = y := by
      apply (D.fm u).emb_inj i
      rw [emb_tpow_smul]
      exact he.symm
    rw [hxy]
    exact hy
  · intro h w hw i hi hs v hv x hx
    exact ⟨_, h w hw i hi hs v hv x hx, emb_tpow_smul D u _ _ x⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
