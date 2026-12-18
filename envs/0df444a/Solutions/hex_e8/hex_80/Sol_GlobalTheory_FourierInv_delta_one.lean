-- Prove2me | solution 1 for GlobalTheory.FourierInv.delta_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:34:40.641611+00:00
-- url     : https://prove2.me/submissions/5025a6b1-d93b-49e5-88e3-22a92321d23b

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_06.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparate
import Definitions.hex_85.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementCartierDualTrace
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7c.hex_81.Thm_GlobalTheory_InfAdeleCM_ext_apply
import Theorems.hex_fe.hex_53.Thm_GlobalTheory_SS_FinUnion_ext_apply
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FourierInv
namespace GlobalTheory.FourierInv
theorem _root_.solution {K : Type} [Field K] {H : Type} [CommRing H] [HopfAlgebra K H]
    [FiniteDimensional K H] :
    (toConv (1 : WithConv (H →ₐ[K] K)).ofConv.toLinearMap : CartierDual K H) = 1 := by
  refine CartierDual.ext_apply fun h => ?_
  rw [CartierDual.one_apply]
  exact AlgHom.convOne_apply (R := K) (A := K) (C := H) h
end GlobalTheory.FourierInv
