-- Prove2me | solution 1 for GlobalTheory.T.upperLeftBlock_eq_one_iff_mem_HK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:21:35.394184+00:00
-- url     : https://prove2.me/submissions/0eeebdd0-297f-4aea-ae3f-e016bc6a5cae

import Mathlib
import Definitions.hex_e6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopBlockEqOneIffMemColHK
import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_0f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopBlockEqOneIffMemColHKStatement
import Theorems.hex_1a.hex_97.Thm_GlobalTheory_topBlock_eq_one_iff_mem_colHK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {κ : Type} [CommRing κ] {n r t : ℕ}, n = r + t → ∀ (hr : r ≤ n) (g : GL (Fin n) κ),
    g ∈ Formalism.L2.Col.blockUT n κ r [t] → (Formalism.L2.DIV.upperLeftBlock hr g = 1 ↔ g ∈ Formalism.L2.Col.HK n κ r [t]) := by
  first | exact @GlobalTheory.topBlock_eq_one_iff_mem_colHK | exact GlobalTheory.topBlock_eq_one_iff_mem_colHK | (intros; apply GlobalTheory.topBlock_eq_one_iff_mem_colHK <;> assumption)
end _root_.GlobalTheory.T
