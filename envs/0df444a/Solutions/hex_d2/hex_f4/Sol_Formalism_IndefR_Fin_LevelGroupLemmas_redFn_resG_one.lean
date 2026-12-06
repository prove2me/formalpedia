-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.redFn_resG_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:24:18.926264+00:00
-- url     : https://prove2.me/submissions/484c5f1b-93ad-471c-8c01-d5c34678c15c

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_2d.hex_58.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_finE_resG_mem_St
import Theorems.hex_d2.hex_1b.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_redFn_resG_zero
import Theorems.hex_76.hex_62.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resG_compl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 160000

section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Lev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}
end Lev
end Formalism.L2.DIV
end
end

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
theorem solution (hε : IsIdempotentElem ε) {g : GA D V} {β : GL (Fin V.rank) (Lev.EAf D)}
    (hg : Lev.finE V g ∈ Formalism.L2.DIV.St β) {PP : Formalism.L2.DIV.Pl D.host.E} {v : HeightOneSpectrum (𝓞 D.host.F)}
    (hv : v.asIdeal = PP.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)))
    (h1 : evalV D.host.F v (sndA D.host.F ε) = 1) :
    Formalism.L2.DIV.redFn β PP (Lev.finE V (resG V ε g)) = Formalism.L2.DIV.redFn β PP (Lev.finE V g) := by
  have h1' : evalV D.host.F v (sndA D.host.F (1 - ε)) = 0 := by rw [map_sub, map_one, map_sub, map_one, h1, sub_self]
  calc Formalism.L2.DIV.redFn β PP (Lev.finE V (resG V ε g))
        = Formalism.L2.DIV.redFn β PP (Lev.finE V (resG V ε g)) *
          Formalism.L2.DIV.redFn β PP (Lev.finE V (resG V (1 - ε) g)) := by
        rw [redFn_resG_zero V hε.one_sub hg hv h1', mul_one]
    _ = Formalism.L2.DIV.redFn β PP (Lev.finE V (resG V ε g) * Lev.finE V (resG V (1 - ε) g)) :=
        (Formalism.L2.DIV.redFn_mul (finE_resG_mem_St V hε hg) (finE_resG_mem_St V hε.one_sub hg) PP).symm
    _ = Formalism.L2.DIV.redFn β PP (Lev.finE V g) := by rw [← map_mul, resG_compl V hε]
