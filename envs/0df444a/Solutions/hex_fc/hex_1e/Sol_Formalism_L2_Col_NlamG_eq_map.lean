-- Prove2me | solution 1 for Formalism.L2.Col.NlamG_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:38:27.989461+00:00
-- url     : https://prove2.me/submissions/a5bd6b97-3f47-4f96-b6df-41dd23fa6cf8

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas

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
    NlamG W Ch u w = (MramL W Ch u).map ((TUmR W Ch u w).restrictScalars (𝓞 X.K)) := by
  ext φ
  constructor
  · rintro ⟨ψ, hψ, e⟩
    exact ⟨⟨ψ, hψ.2⟩, hψ.1, Subtype.ext e⟩
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨ψ.1, ⟨hψ, ψ.2⟩, rfl⟩
end Formalism.L2.Col
