-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.congr_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:44:12.330472+00:00
-- url     : https://prove2.me/submissions/fe1918ed-8a64-431f-8ae9-9f19387c5849

import Mathlib
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution {K : Type u} [Field K]
    {C D C' D' : WeierstrassCurve K} [C.IsElliptic] [D.IsElliptic] [C'.IsElliptic]
    [D'.IsElliptic] (hC : C = D) (hC' : C' = D') (φ : Isogeny C C') :
    (φ.congr hC hC').congr hC.symm hC'.symm = φ := by
  subst hC hC'
  rfl
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
