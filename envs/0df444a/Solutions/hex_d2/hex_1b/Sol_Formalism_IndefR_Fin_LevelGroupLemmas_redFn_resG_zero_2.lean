-- Prove2me | solution 2 for Formalism.IndefR.Fin.LevelGroupLemmas.redFn_resG_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:25:34.148173+00:00
-- url     : https://prove2.me/submissions/e396d066-092b-4d29-8121-3166b62383dc

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_cb.hex_fd.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resM_zero_left
import Theorems.hex_b3.hex_3f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_mt_resG
import Theorems.hex_88.hex_6f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_finE_val
import Theorems.hex_76.hex_5b.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_toEAf_alg
import Theorems.hex_2d.hex_58.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_finE_resG_mem_St
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_37.hex_f6.Thm_Formalism_L2_DIV_reduction_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D) {ε : AF D.host.F}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution (hε : IsIdempotentElem ε) {g : GA D V} {β : GL (Fin V.rank) (Lev.EAf D)}
    (hg : Lev.finE V g ∈ Formalism.L2.DIV.St β) {PP : Formalism.L2.DIV.Pl D.host.E} {v : HeightOneSpectrum (𝓞 D.host.F)}
    (hv : v.asIdeal = PP.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)))
    (h0 : evalV D.host.F v (sndA D.host.F ε) = 0) :
    Formalism.L2.DIV.redFn β PP (Lev.finE V (resG V ε g)) = 1 := by
  refine Formalism.L2.DIV.reduction_local D.host.F D.host.E V.rank β PP v hv _ (finE_resG_mem_St V hε hg) ?_
  apply Units.ext
  show ((Lev.finE V (resG V ε g) : GL (Fin V.rank) (Lev.EAf D)) : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D)).map
    (Formalism.UG.prV (E := D.host.E) v) = 1
  rw [finE_val, mt_resG V hε, resM_map, resM_map, toEAf_alg]
  have hp : Formalism.UG.prV (E := D.host.E) v ((1 : D.host.E) ⊗ₜ[D.host.F] sndA D.host.F ε) = 0 := by
    show (Algebra.TensorProduct.map (AlgHom.id D.host.F D.host.E) (Formalism.UG.evalV D.host.F v))
      ((1 : D.host.E) ⊗ₜ[D.host.F] sndA D.host.F ε) = 0
    rw [Algebra.TensorProduct.map_tmul]
    have : Formalism.UG.evalV D.host.F v (sndA D.host.F ε) = 0 := h0
    rw [this, TensorProduct.tmul_zero]
  rw [hp, resM_zero_left]
end Formalism.IndefR.Fin.LevelGroupLemmas
