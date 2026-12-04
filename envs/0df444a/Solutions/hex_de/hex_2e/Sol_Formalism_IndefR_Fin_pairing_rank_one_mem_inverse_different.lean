-- Prove2me | solution 1 for Formalism.IndefR.Fin.pairing_rank_one_mem_inverse_different
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:32:47.723687+00:00
-- url     : https://prove2.me/submissions/bfb68370-daca-467d-871a-48cc8e6d1e62

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_e7.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharDual
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_2f.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PairingRankOneMemInverseDifferent
import Theorems.hex_3a.hex_b6.Thm_Formalism_IndefR_Fin_hermitian_rank_one_rank_one
import Theorems.hex_81.hex_01.Thm_Formalism_IndefR_Fin_xi_dual
import Theorems.hex_46.hex_eb.Thm_Formalism_IndefR_Fin_trace_mul_alg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
open scoped Pointwise
namespace Formalism.IndefR.Fin
theorem _root_.solution (S T : HSp D) {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)} (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    {c c' : D.host.E} (hc : c ∈ D.host.AA) (hc' : c' ∈ D.host.AA) {s s' : Fin S.rank → D.host.E} (hs : s ∈ ΛS)
    (hs' : s' ∈ ΛS) {t t' : Fin T.rank → D.host.E} (ht : t ∈ ΛT) (ht' : t' ∈ ΛT) :
    betaO S T (rk1 S T c s t) (rk1 S T c' s' t') ∈ invDiff D.host.F := by
  obtain ⟨b1, hb1⟩ := (hS.2 s').1 hs' s hs
  obtain ⟨b2, hb2⟩ := (hT.2 t).1 ht t' ht'
  intro y
  obtain ⟨z, hz⟩ := xi_dual hc hc' (b1 * b2 * algebraMap (𝓞 D.host.F) (𝓞 D.host.E) y)
  refine ⟨z, ?_⟩
  unfold betaO
  rw [hermitian_rank_one_rank_one, ← trace_mul_alg, Algebra.trace_trace]
  rw [← hz]
  congr 1
  have e1 : hF S s s' = (b1 : D.host.E) := by rw [hb1]; rfl
  have e2 : hF T t' t = (b2 : D.host.E) := by rw [hb2]; rfl
  rw [e1, e2]
  show _ = D.host.xi0 * c * star c' * ((b1 : D.host.E) * (b2 : D.host.E) * algebraMap D.host.F D.host.E (y : D.host.F))
  ring
end Formalism.IndefR.Fin
