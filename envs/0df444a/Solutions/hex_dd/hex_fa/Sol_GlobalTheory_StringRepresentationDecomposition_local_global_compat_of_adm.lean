-- Prove2me | solution 1 for GlobalTheory.StringRepresentationDecomposition.local_global_compat_of_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:48.478761+00:00
-- url     : https://prove2.me/submissions/9a0c45f3-2f4c-44d4-85db-86535605db72

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChange
import Definitions.hex_97.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepUniqueBaseChange
import Definitions.hex_ee.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGlobalCompatibility
import Theorems.hex_ec.hex_eb.Thm_GlobalTheory_BaseChangeConj_rep_conj_of_baseChange
import Theorems.hex_51.hex_53.Thm_GlobalTheory_GalIsoBC_galRep_isobaric


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
namespace GlobalTheory.StringRepresentationDecomposition
theorem _root_.solution : ∀ D : D7, SumRepresentations.AdmA D → LGC D := by
  intro D hA i r hr w hw x
  obtain ⟨ht, _, h1, h2, _, _, h5⟩ := hA
  obtain ⟨P, hP⟩ := D.naut.pt_surj i x
  obtain ⟨Pa, hPa⟩ := h1 i P
  obtain ⟨ρ, hc, hss, hwd, hl⟩ := GlobalTheory.GalIsoBC.galRep_isobaric D ht h2 i P Pa hPa
  obtain ⟨Pm, hPm⟩ := GlobalTheory.BaseChangeConj.rep_conj_of_baseChange D h5 i r hr x P Pa hP hPa ρ hc hss
    (fun w _ => hwd w)
  refine ⟨P, hP, ?_⟩
  have hsp := D.nd.SQ_split i w hw
  rw [← hPa.2.2.2.1 w hsp, ← hwd w]
  have hok : SumRepresentations.At.WDok D.nd D.naut i ρ w := by
    by_cases hwl : w ∈ placesOver D.host.E (D.nd.l i)
    · exact Or.inr (hl w hwl).1
    · exact Or.inl hwl
  exact ((ht.2.2.2.2.2 i).2.1 _ ρ _ hc Pm hPm).2.1 w hok
end GlobalTheory.StringRepresentationDecomposition
