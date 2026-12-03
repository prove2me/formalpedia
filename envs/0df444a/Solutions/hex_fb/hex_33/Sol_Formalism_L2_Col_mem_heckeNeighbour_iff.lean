-- Prove2me | solution 1 for Formalism.L2.Col.mem_heckeNeighbour_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:09:51.642484+00:00
-- url     : https://prove2.me/submissions/fb3ee432-e076-4f20-9ffe-1f4048044ace

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
import Theorems.hex_6e.hex_dd.Thm_Formalism_L2_Col_DecoSet_mem_heckeNb
import Theorems.hex_11.hex_b0.Thm_Formalism_L2_Col_conjIdeal_ne_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {i : ℕ} {d e : DecoSet E n ST SG} :
    e ∈ d.heckeNb P.asIdeal i ↔ IsHeckeNbr P.asIdeal i d.1.N e.1.N ∧ e.1.f = d.1.f ∧ e.1.be = d.1.be :=
  DecoSet.mem_heckeNb P.ne_bot (conjIdeal_ne_bot P.ne_bot) i d e
end Formalism.L2.Col
