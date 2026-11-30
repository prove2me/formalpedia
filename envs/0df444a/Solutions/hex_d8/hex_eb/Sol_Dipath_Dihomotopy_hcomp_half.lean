-- Prove2me | solution 1 for Dipath.Dihomotopy.hcomp_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:30:38.40716+00:00
-- url     : https://prove2.me/submissions/9a264d54-8449-4b36-b4a3-d902376de46c

import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_cd.hex_0a.Def_Lean4_trans_refl
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy

set_option autoImplicit true
universe u v
open unitIAux
open DirectedUnitInterval
open scoped unitInterval
variable {X : Type u} {Y : Type v}
variable [DirectedSpace X] [DirectedSpace Y]
variable {x y z : X}
noncomputable section
open Dipath
open Dipath.Dihomotopy
variable {p₀ q₀ : Dipath x y} {p₁ q₁ : Dipath y z}
namespace Dipath.Dihomotopy
theorem _root_.solution (F : Dihomotopy p₀ q₀) (G : Dihomotopy p₁ q₁) (t : I) :
    F.hcomp G (t, ⟨1/2, by norm_num, by norm_num⟩) = y :=
  show ite _ _ _ = _ by norm_num
end Dipath.Dihomotopy
