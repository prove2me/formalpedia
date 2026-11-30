-- Prove2me | solution 1 for Formalism.L2.SG.LocVol.typFacts_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:15:23.384957+00:00
-- url     : https://prove2.me/submissions/abcc48ef-7001-4d39-a22d-919fed68a213

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Theorems.hex_1b.hex_5c.Thm_Formalism_L2_SG_LocVol_gAt_prime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVol
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct Classical
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
namespace Formalism.L2.SG.LocVol
theorem _root_.solution (h1 : GSplitX X) (h2 : TCongX X u u') (h3 : KapX X u u') : TypFacts X u u' :=
  fun p => ⟨gAt_prime X p.1, (h1 p).1, (h1 p).2, h2 p, h3 p⟩
end Formalism.L2.SG.LocVol
