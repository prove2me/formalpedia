-- Prove2me | solution 1 for GlobalTheory.FunObj.levJ_open_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:16:43.852659+00:00
-- url     : https://prove2.me/submissions/14fc97f0-7660-4fe3-bcb9-dc341003a9e3

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_3b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastSmulMemHatL
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Theorems.hex_d9.hex_ef.Thm_GlobalTheory_FunObj_levCol_lt
import Theorems.hex_5a.hex_3d.Thm_GlobalTheory_FunObj_levCol_top
import Theorems.hex_92.hex_fd.Thm_GlobalTheory_FunObj_node_isV
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d5.hex_c0.Thm_GlobalTheory_ChiGrid_Places_modul_ne_bot
import Theorems.hex_db.hex_0a.Thm_GlobalTheory_ChiGrid_colY_lt
import Theorems.hex_6e.hex_b2.Thm_GlobalTheory_FunObj_congLev_open_compact
import Theorems.hex_f6.hex_20.Thm_GlobalTheory_ParahoricCompact_isCompact_levG
import Theorems.hex_b9.hex_5a.Thm_GlobalTheory_ParahoricCompact_isOpen_comap_lev
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {G : GridData L sc}
namespace GlobalTheory.FunObj
theorem _root_.solution (G : GridData L sc) {μ0 : T} (hL : L.Is μ0) (t : T) {X : Node} (h : X.InRange D.R.m) :
    IsOpen (((levJ G t X).comap (Lev.finE (G.V X)) : Subgroup (GA D (G.V X))) : Set (GA D (G.V X))) ∧
      IsCompact ((Lev.levA (G.V X) (levJ G t X) : Subgroup (GA D (G.V X))) : Set (GA D (G.V X))) := by
  have hc := congLev_open_compact _ (node_isV G hL h).sd.1 (G.pl.modul_ne_bot sc)
  have hm := congLev_open_compact _ (node_isV G hL h).sd.1 (𝔪 := ⊤) top_ne_bot
  have key : ∀ (Y : LSp D) (V : HSp D) Λ β (d : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank)
      (K : Subgroup (GL (Fin Y.sp.rank) (Lev.EAf D))), Y = ⟨V, Λ⟩ → HEq K (Formalism.L2.DIV.lev D.sp.cm V.gram β d) →
      IsOpen ((K.comap (Lev.finE Y.sp) : Subgroup (GA D Y.sp)) : Set (GA D Y.sp)) ∧
        IsCompact ((Lev.levA Y.sp K : Subgroup (GA D Y.sp)) : Set (GA D Y.sp)) := by
    rintro _ V Λ β d K rfl e
    obtain rfl := eq_of_heq e
    exact ⟨GlobalTheory.ParahoricCompact.isOpen_comap_lev V β d, GlobalTheory.ParahoricCompact.isCompact_levG V β d⟩
  rcases X with ⟨_ | i, _ | j⟩ | i | _ | j
  any_goals first | exact hc | exact hm
  by_cases hj : j + 1 < D.R.m
  · exact key _ _ _ _ _ _ (colY_lt L hj) (levCol_lt L t hj)
  · exact key _ _ _ _ _ _ (if_neg hj) (levCol_top L t hj)
end GlobalTheory.FunObj
