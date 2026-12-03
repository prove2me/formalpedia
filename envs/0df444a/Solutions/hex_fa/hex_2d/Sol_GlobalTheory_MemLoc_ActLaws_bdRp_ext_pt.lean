-- Prove2me | solution 1 for GlobalTheory.MemLoc.ActLaws.bdRp_ext_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:39:54.996067+00:00
-- url     : https://prove2.me/submissions/7d2d017f-ad7c-4a6a-b586-84ef69f436c6

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Theorems.hex_e2.hex_24.Thm_GlobalTheory_MemLoc_ActLaws_endo_ext_pt
import Theorems.hex_76.hex_15.Thm_DeRhamPlusEquivExists_Bridge_exists_bdRp_equiv
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_MemLoc_CrisUnique_exists_isEps
import Theorems.hex_a0.hex_4c.Thm_GlobalTheory_MemLoc_Model_exists_isEps
import Theorems.hex_1d.hex_5f.Thm_GlobalTheory_MemLoc_thetaP_facts
import Theorems.hex_ff.hex_40.Thm_GlobalTheory_RingIface_exists_bdRp_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ActLaws
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.ActLaws
theorem _root_.solution (f : Per.AinfP l →+* Per.AinfP l) (hf : Per.kerP l ≤ (Per.kerP l).comap f)
    (φ ψ : Per.BdRp l →+* Per.BdRp l)
    (hφ : ∀ r, φ (algebraMap (Per.AinfP l) (Per.BdRp l) r) = algebraMap (Per.AinfP l) (Per.BdRp l) (f r))
    (hψ : ∀ r, ψ (algebraMap (Per.AinfP l) (Per.BdRp l) r) = algebraMap (Per.AinfP l) (Per.BdRp l) (f r))
    (x : Per.BdRp l) : φ x = ψ x := by
  obtain ⟨e, he, -⟩ := GlobalTheory.RingIface.exists_bdRp_equiv l
  have hfg : (Per.kerP l).FG := by
    obtain ⟨ε, hε⟩ := GlobalTheory.MemLoc.Model.exists_isEps l
    rw [(GlobalTheory.MemLoc.thetaP_facts l).2.2.2.2.2.2 ε hε]
    exact Submodule.fg_span_singleton _
  exact endo_ext_pt _ hfg (algebraMap (Per.AinfP l) (Per.BdRp l)) e he f hf φ ψ hφ hψ x
end GlobalTheory.MemLoc.ActLaws
