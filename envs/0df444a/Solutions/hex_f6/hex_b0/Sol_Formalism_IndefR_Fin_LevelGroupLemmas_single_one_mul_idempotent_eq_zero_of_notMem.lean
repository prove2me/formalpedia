-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.single_one_mul_idempotent_eq_zero_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:28:21.394615+00:00
-- url     : https://prove2.me/submissions/e2e941de-8222-43b6-ae6a-5dc2d702d9a0

import Definitions.hex_d8.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AlgebraMapAEEqZero
import Definitions.hex_1d.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_RestrictedBlockMemBlockTriangular
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_af.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitOrInertP
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceFinal
import Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
import Definitions.hex_77.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLinF
import Definitions.hex_b9.hex_0b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LawStep
import Theorems.hex_02.hex_87.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_sA_orth__ed8ab73850fa
import Theorems.hex_44.hex_fa.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_idemSum_below_inj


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
open Formalism.IndefR.Datum
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
open Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {P : Finset (Formalism.L2.DIV.Pl D.host.E)} {e : AE D} {es : Formalism.L2.DIV.Pl D.host.E → AE D}
open Classical
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution (hes : ∀ PP ∈ P, Formalism.L2.NTheta.IsIdemAt (es PP) PP) (he : e = ∑ PP ∈ P, es PP)
    (hc : e * cA D e = 0) {a : Formalism.L2.DIV.Pl D.host.E} {A : Finset (Formalism.L2.DIV.Pl D.host.E)} (ha : a ∉ A)
    (hsub : insert a A ⊆ P) : sA (belowPl a) (1 : (belowPl a).adicCompletion D.host.F) * epsP A = 0 := by
  rw [epsP, Finset.mul_sum]
  refine Finset.sum_eq_zero fun PP hPP => sA_orth' fun hv => ?_
  have := idemSum_below_inj hes he hc (hsub (Finset.mem_insert_self a A)) (hsub (Finset.mem_insert_of_mem hPP)) hv
  exact ha (this ▸ hPP)
end Formalism.IndefR.Fin.LevelGroupLemmas
