-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.vacFixOff_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:14:37.754544+00:00
-- url     : https://prove2.me/submissions/9ccd5569-cbb4-460b-be26-825a696ca7cc

import Definitions.hex_23.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SbHalfHalfInd
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_d8.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AlgebraMapAEEqZero
import Theorems.hex_3c.hex_b1.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_idemS_empty
import Theorems.hex_bb.hex_e8.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_idemS_idem
import Theorems.hex_93.hex_e2.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_idemS_insert
import Theorems.hex_22.hex_ac.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_idemS_mul_sA
import Theorems.hex_e2.hex_bb.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_loc_fix
import Theorems.hex_18.hex_cd.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_om_fix_of_trunc
import Theorems.hex_f7.hex_69.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resG_inv
import Theorems.hex_0f.hex_8c.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resG_orth
import Theorems.hex_de.hex_66.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resG_zero_eps
import Theorems.hex_df.hex_92.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_sA_idem
import Theorems.hex_53.hex_c7.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_mt_resG__239199bf1c57
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (hSL : SplitLin D) (hPM : PlaceModelAt D) (hSOI : SplitOrInert D)
    (hLP : ∀ (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
      (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (βS : GL (Fin S.rank) (Lev.EAf D))
      (βT : GL (Fin T.rank) (Lev.EAf D)), IsSelfDualC S ΛS → IsSelfDualC T ΛT → Formalism.L2.DIV.IsFrame βS ΛS →
        Formalism.L2.DIV.IsFrame βT ΛT → LatPres ΛS ΛT βS βT) :
    VacFixOffO D := by
  intro ψ S T χS χT om hW hI hrk hev ΛS ΛT hsS hsT βS βT hfS hfT P e he huS huT f₀ hf₀ hlat hn g h hgf hhf hgS hhT
    hgP hhP
  have hLP' := hLP S T ΛS ΛT βS βT hsS hsT hfS hfT
  refine om_fix_of_trunc hW hf₀ hgf hhf (fun A => resG S (idemS A) g) (fun A => resG T (idemS A) h)
    (fun A => mt_resG' (idemS_idem A) g) (fun A => by rw [resG_inv (idemS_idem A)]; exact mt_resG' (idemS_idem A) g⁻¹)
    (fun A => mt_resG' (idemS_idem A) h) (fun A => by rw [resG_inv (idemS_idem A)]; exact mt_resG' (idemS_idem A) h⁻¹)
    (fun A => ?_)
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [idemS_empty, resG_zero_eps (V := S), resG_zero_eps (V := T)]
    rw [← Prod.one_eq_mk, map_one, Module.End.one_apply]
  | insert v A hv ih =>
    have hmul : idemS (insert v A) = sA v 1 + idemS A := by rw [idemS_insert hv, add_comm]
    have horth : sA v (1 : v.adicCompletion D.host.F) * idemS A = 0 := by rw [mul_comm]; exact idemS_mul_sA hv
    simp only [hmul]
    rw [← resG_orth (V := S) (sA_idem v) (idemS_idem A) horth g, ← resG_orth (V := T) (sA_idem v) (idemS_idem A) horth h,
      ← Prod.mk_mul_mk, map_mul, Module.End.mul_apply, ih]
    exact loc_fix hSL hPM hSOI hW hI hrk hev hsS hsT hfS hfT hLP' he huS huT hf₀ hlat hn hgf hhf hgS hhT hgP hhP v
