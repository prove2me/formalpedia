-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.omNatB_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:37:27.066755+00:00
-- url     : https://prove2.me/submissions/47dae7c3-c191-4089-86f4-77ef727a200c

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_2a.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_OmNatB
import Theorems.hex_e8.hex_7c.Thm_CrystallineSemistableComparison_Onto_FormNaturality_pull_rep
import Theorems.hex_b1.hex_2a.Thm_CrystallineSemistableComparison_Onto_FormNaturality_uniqV
import Theorems.hex_2a.hex_c6.Thm_GlobalTheory_T_onto_form_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : OmNat := by
  intro K _ Z Y p q u hu V V' hV h
  refine ⟨FormNaturality.phi u hu hV, fun g => rfl, fun a e e' he he' ω => ?_⟩
  have hFL := GlobalTheory.T.onto_form_laws
  have key : ((morV u hu a h).pull a).comp e = e'.comp (omMap (FormNaturality.phi u hu hV) a) := by
    refine LinearMap.ext_on (hFL K (Sec p V) (Sec q V') a).1 ?_
    rintro _ ⟨g₀, g, rfl⟩
    change (morV u hu a h).pull a (e (form K g₀ g)) = e' (omMap (FormNaturality.phi u hu hV) a (form K g₀ g))
    rw [((hFL K (Sec p V) (Sec q V') a).2 (FormNaturality.phi u hu hV)).1]
    have h1 := FormNaturality.pull_rep u hu hV h g₀ g (e (form K g₀ g)) (he g₀ g (FormNaturality.cl p V))
    have h2 := he' (FormNaturality.phi u hu hV g₀) (fun j => FormNaturality.phi u hu hV (g j)) (FormNaturality.cl q V')
    exact FormNaturality.uniqV _ _ _ h1 h2
  exact LinearMap.congr_fun key ω
end CrystallineSemistableComparison.Onto
