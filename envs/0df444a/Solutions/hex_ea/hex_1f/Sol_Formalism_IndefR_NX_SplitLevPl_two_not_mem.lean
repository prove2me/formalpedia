-- Prove2me | solution 1 for Formalism.IndefR.NX.SplitLevPl.two_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:13:09.134068+00:00
-- url     : https://prove2.me/submissions/17aa2660-6d13-462f-964e-37e0e3f6cc33

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_dc.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_DisjointSplitLevelPlaces
import Theorems.hex_7f.hex_68.Thm_Formalism_IndefR_NX_natCast_not_mem_of_coprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum Formalism.IndefR.Lev
open scoped TensorProduct ComplexOrder
open Classical
open Formalism Formalism.IndefR Formalism.IndefR.NX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.NX
namespace SplitLevPl
theorem _root_.solution {S : ExpSet D} {PP : Formalism.L2.DIV.Pl D.host.E} (h : SplitLevPl S PP) :
    (2 : 𝓞 D.host.E) ∉ PP.asIdeal := by
  obtain ⟨p, hp, h2, -, -, -, hpm⟩ := h
  have hc : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 h2
  have := natCast_not_mem_of_coprime hc hpm
  exact_mod_cast this
end SplitLevPl
end Formalism.IndefR.NX
