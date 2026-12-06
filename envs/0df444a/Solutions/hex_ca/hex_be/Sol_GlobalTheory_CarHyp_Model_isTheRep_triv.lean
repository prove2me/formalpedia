-- Prove2me | solution 1 for GlobalTheory.CarHyp.Model.isTheRep_triv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:51:49.972386+00:00
-- url     : https://prove2.me/submissions/0874a3cd-c285-4539-8de2-226b45cac8ee

import Mathlib
import Definitions.hex_2c.hex_db.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiAboveLHyp_dc34e24a8da0dec5
import Definitions.hex_79.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DualIsConjOfIsCsd_cc7e0bf2c57fe70a
import Definitions.hex_e8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleConjOfTraceEqual
import Definitions.hex_8d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilTraceEqOfSameWd
import Definitions.hex_61.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterInvariantUnderConjugation
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_a8.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLocCompTrivIff_a0637ddb46c00027
import Theorems.hex_52.hex_0c.Thm_GlobalTheory_CarHyp_Model_IsAssoc_wdOf_triv
import Theorems.hex_d2.hex_5f.Thm_GlobalTheory_CarHyp_Model_isAssoc_triv
import Theorems.hex_4e.hex_32.Thm_GlobalTheory_GalOfCusp_Model_isWDOf_one
import Theorems.hex_09.hex_25.Thm_GlobalTheory_TheRec_RecUnique_isTheRec_of_isRec
import Theorems.hex_19.hex_7f.Thm_GlobalTheory_TraceConjWeil_main
import Theorems.hex_12.hex_aa.Thm_GlobalTheory_WdTrace_trace_eq_of_isWDOf
import Theorems.hex_49.hex_d0.Thm_GlobalTheory_WeilDeligne_isWDOf_wdOf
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CarHyp GlobalTheory.CarHyp.Model
open GlobalTheory.TheRec
variable {E : Type} (Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {a : ℕ}
theorem solution (hL : GlobalTheory.Published.LocalLanglandsGL) (hU : RecUnique) :
    IsTheRep (CuspSub.triv E (le_refl 1)) ι (1 : G E Ω →* GL (Fin 1) (Qbar l)) := by
  refine ⟨isAssoc_triv Ω ι, fun R hR => GlobalTheory.TraceConjWeil.main E Ω l 1 1 R continuous_const hR.cont
    (isAssoc_triv Ω ι).ss hR.ss fun w hl A h σ => ?_⟩
  obtain ⟨rc, hrc, -⟩ := hL.1 E Ω A w h
  refine GlobalTheory.WdTrace.trace_eq_of_isWDOf E Ω l ι 1 1 R w A h _ (GlobalTheory.GalOfCusp.Model.isWDOf_one hl h ι) ?_ σ
  rw [← IsAssoc.wdOf_triv Ω ι hR hl h (hU.isTheRec_of_isRec hrc)]
  exact isWDOf_wdOf hl ι (Units.continuous_val.comp hR.cont)
