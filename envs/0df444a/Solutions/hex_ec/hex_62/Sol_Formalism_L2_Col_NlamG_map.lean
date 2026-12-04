-- Prove2me | solution 1 for Formalism.L2.Col.NlamG_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:52:44.097583+00:00
-- url     : https://prove2.me/submissions/ccd245b2-28f1-4211-a028-1152e1f57a75

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Theorems.hex_f3.hex_f1.Thm_Formalism_L2_Col_scaled_ramified_le_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) :
    (NlamG W Ch u w).map ((ramIncl W Ch u).restrictScalars (𝓞 X.K)) = scaledRamifiedLattice W Ch u w := by
  ext φ
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    exact hψ
  · intro h
    exact ⟨⟨φ, scaled_ramified_le_span W Ch u w h⟩, h, rfl⟩
end Formalism.L2.Col
