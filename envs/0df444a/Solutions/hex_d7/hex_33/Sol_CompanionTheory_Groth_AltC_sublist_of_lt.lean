-- Prove2me | solution 1 for CompanionTheory.Groth.AltC.sublist_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:27:36.082225+00:00
-- url     : https://prove2.me/submissions/3e89dc4a-58da-4ca9-a406-e3e2dd4d1f4a

import Mathlib
import Definitions.hex_55.hex_cd.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskyCosets_Imports
import Definitions.hex_c6.hex_f3.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_AltComb
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Zc.Cos
open CompanionTheory CompanionTheory.Groth CompanionTheory.Groth.AltC
namespace CompanionTheory.Groth.AltC
theorem _root_.solution {l m : List ℕ} (hl : l.Pairwise (· < ·)) (hm : m.Pairwise (· < ·))
    (hs : ∀ x ∈ l, x ∈ m) : l.Sublist m :=
  List.sublist_of_subperm_of_pairwise (List.subperm_of_subset hl.nodup hs) hl hm
end CompanionTheory.Groth.AltC
