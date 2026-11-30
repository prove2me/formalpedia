-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.U0.int_spanS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:45:00.243486+00:00
-- url     : https://prove2.me/submissions/c1d064c4-7592-4c8e-b531-d4fa059e90c5

import Definitions.hex_96.hex_93.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsPrimitiveNorm
import Definitions.hex_c9.hex_39.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LinearIndependentOfGramDetNeZero
import Definitions.hex_6a.hex_27.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanSInduction
import Definitions.hex_ec.hex_ae.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsOrthTuple
import Theorems.hex_56.hex_92.Thm_Formalism_HermitianLattices_Ext_L3_U0_spanS_induction
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.U0
open WA
variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
variable {S : Subring K} {π : K} {h : V →ₗ⋆[K] V →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.U0
theorem _root_.solution (hS : IsHermSemilocal S) {n : ℕ} {x : Fin n → V}
    (hx : ∀ i j, h (x i) (x j) ∈ S) : ∀ a ∈ spanS S x, ∀ b ∈ spanS S x, h a b ∈ S := by
  intro a ha
  refine spanS_induction (by simp [S.zero_mem]) (fun b c hb hc => by
    rw [map_add]; exact S.add_mem hb hc) (fun c hc b hb => by
    rw [map_smul]; exact S.mul_mem hc hb) (fun j => ?_)
  revert a
  refine spanS_induction (by simp [S.zero_mem]) (fun b c hb hc => by
    rw [map_add, LinearMap.add_apply]; exact S.add_mem hb hc) (fun c hc b hb => by
    rw [map_smulₛₗ, LinearMap.smul_apply]; exact S.mul_mem (hS.star_mem _ hc) hb)
    (fun i => hx i j)
end Formalism.HermitianLattices.Ext.L3.U0
